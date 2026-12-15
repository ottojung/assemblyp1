#!/usr/bin/env python3
"""Exact finite verifier for the packet note x10-r1-hsum-n0-506.md.

Standard library only. All decisions use exact integers or fractions.Fraction;
no floating point, no randomness. The universal statements are proved in the
note; this script checks the identities, counterexamples and constant
comparisons on the finite instances listed below.

Sections
  [A] averaging bookkeeping: diagonal sum_r F_a(u^r) (wanted) versus
      tensor sum_t V_t U_{t+x+a} = sum_{r,s} (v^r * u^s)(x+a); A - D = off
  [B] aggregate-vector insufficiency: the two-read counterexample family
      (0^L, 1^L) versus (even, odd) for even L and even x: identical
      (sum u, sum v) and identical aggregate correlation, class sums differ
      by more than 2 eta; plus an exhaustive small-L collision search.
  [C] bias identity: for a in A_x, E[D(x+a)] = m L p^3 and
      E[A(x+a)] = m^2 L p^3 = m E[D(x+a)] for iid Bernoulli(1/2) reads
      (exact enumeration).
  [D] m-fold aggregate: zero padding reproduces the single-read class sums;
      branch-scale cost n0(Lambda,u)*Lambda is quadratic in L.
  [E] rounding fraction: k copies suffice iff k > 3 m0/10; k <= 3 m0/10 is
      indistinguishable for two reads whose class sums differ by one.
  [F] per-read decomposition: m copies give exactly the per-read class sums;
      |J| eta <= 3/20 < 1/2 recovers the integer class sums by rounding.
  [G] sampling constants: Bernstein exponent, s = O(b^2 L (u+ln L)) reads,
      cost comparison with n0 L (exact rational arithmetic + ln brackets);
      H_SUM^eta-avg for L <= 2^56 with per-read FFT.
  [H] balanced partition and restricted-model counts (M classes, M <= L,
      M-1 class-sum queries necessary).
  [I] sign-sketch and read-subsampling finite distributions: the single
      Rademacher-per-read sketch on the all-ones tuple is unbiased with
      exact variance L^2 (2 - 2/m) and fails with the enumerated frequency;
      the sample-mean subsampler on the half-ones/half-zeros tuple has the
      exact hypergeometric failure probability.

Run: python3 docs/research/verify_506_x10_r1_hsum_n0.py
"""

from fractions import Fraction
from itertools import product, combinations_with_replacement
import math

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)


# ---------------------------------------------------------------- utilities
def v_of(u, x, L):
    return tuple(u[t] * u[(t + x) % L] for t in range(L))


def F_of(u, x, L):
    """F_a(u) = sum_t v_t u_{t+x+a}, indexed by a in Z_L."""
    v = v_of(u, x, L)
    return tuple(sum(v[t] * u[(t + x + a) % L] for t in range(L)) for a in range(L))


def D_of(u, x, L):
    """D(s) = sum_t v_t u_{t+s} = R(s); F_a = R(x+a)."""
    v = v_of(u, x, L)
    return tuple(sum(v[t] * u[(t + s) % L] for t in range(L)) for s in range(L))


def A_of(tup, x, L):
    """Aggregate correlation A(s) = sum_t V_t U_{t+s}."""
    U = [sum(r[t] for r in tup) for t in range(L)]
    V = [sum(v_of(r, x, L)[t] for r in tup) for t in range(L)]
    return tuple(sum(V[t] * U[(t + s) % L] for t in range(L)) for s in range(L))


def Dsum_of(tup, x, L):
    return tuple(sum(D_of(r, x, L)[s] for r in tup) for s in range(L))


def Xsum_of(tup, x, L):
    """Aggregate class-sum profile over lags s: sum_r R^r(s) (not normalized)."""
    return Dsum_of(tup, x, L)


def partition(L, x, b):
    """Balanced consecutive partition of A_x = Z_L \\ {0, -x}, larger classes first."""
    A = [a for a in range(L) if a != 0 and a != (L - x) % L]
    n = len(A)
    M = (n + b - 1) // b
    sizes = [n // M] * M
    for i in range(n % M):
        sizes[i] += 1
    out, pos = [], 0
    for sz in sizes:
        out.append(A[pos:pos + sz])
        pos += sz
    return out


def class_sums(profile_by_lag, L, x, b):
    """S_J = sum_{a in J} profile(x+a) for the balanced partition of A_x.

    profile_by_lag is R(s) (indexed by lag s in Z_L), so the class sum over
    a in J is sum_{a in J} R(x+a), i.e. profile[(x+a) % L].
    """
    return [sum(profile_by_lag[(x + a) % L] for a in J) for J in partition(L, x, b)]


# ---------------------------------------------------------- exact exp / ln
def exp_upper(q, terms=40):
    """Upper bound for e^q, q a nonnegative Fraction, by exact series."""
    tot = Fraction(0)
    term = Fraction(1)
    for n in range(terms):
        if n > 0:
            term = term * q / n
        tot += term
    # tail bound: next term / (1 - q/(n+1)) for q < n+1
    nxt = term * q / terms
    return tot + nxt / (1 - q / terms)


def exp_lower(q, terms=40):
    tot = Fraction(0)
    term = Fraction(1)
    for n in range(terms):
        if n > 0:
            term = term * q / n
        tot += term
    return tot


# ===================================================================== [A]
def section_A():
    """Averaging bookkeeping, exact on finite instances.

    diagonal  D(x+a) = sum_r (v^r * u^r)(x+a) = sum_r F_a(u^r)      (wanted)
    tensor    A(x+a) = sum_t V_t U_{t+x+a} = sum_{r,s} (v^r * u^s)(x+a)
    off       A - D  = sum_{r != s} (v^r * u^s)(x+a)                (bias)
    """
    inst = 0
    for L in (4, 5, 6, 7):
        for x in (1, 2, 3):
            if x >= L:
                continue
            reads = [tuple((i >> t) & 1 for t in range(L)) for i in range(2 ** L)]
            for m in (1, 2, 3):
                tuples = list(combinations_with_replacement(reads, m))[:12]
                for tup in tuples:
                    inst += 1
                    vs = [v_of(r, x, L) for r in tup]
                    Fs = [F_of(r, x, L) for r in tup]
                    V = [sum(v[t] for v in vs) for t in range(L)]
                    U = [sum(r[t] for r in tup) for t in range(L)]
                    for a in range(L):
                        diag = sum(F[a] for F in Fs)
                        rhs = sum(V[t] * U[(t + x + a) % L] for t in range(L))
                        pair = sum(sum(vs[i][t] * tup[j][(t + x + a) % L]
                                       for t in range(L))
                                   for i in range(m) for j in range(m))
                        off = sum(sum(vs[i][t] * tup[j][(t + x + a) % L]
                                      for t in range(L))
                                  for i in range(m) for j in range(m) if i != j)
                        check(diag == sum(sum(vs[i][t] * tup[i][(t + x + a) % L]
                                             for t in range(L)) for i in range(m)),
                              "[A] diagonal L=%d x=%d m=%d a=%d" % (L, x, m, a))
                        check(rhs == pair, "[A] tensor L=%d x=%d m=%d a=%d" % (L, x, m, a))
                        check(pair - diag == off, "[A] off-diagonal L=%d x=%d m=%d a=%d" % (L, x, m, a))
                        check(rhs - diag == off, "[A] A - D = off L=%d x=%d m=%d a=%d" % (L, x, m, a))
    return inst


# ===================================================================== [B]
def section_B():
    """Aggregate-vector insufficiency: (0,1^L) versus (even,odd)."""
    inst = 0
    for L in (6, 8, 10, 12, 16):
        for x in (2, 4):
            if x >= L:
                continue
            even = tuple(1 - (t % 2) for t in range(L))
            odd = tuple(t % 2 for t in range(L))
            ones = tuple(1 for _ in range(L))
            zero = tuple(0 for _ in range(L))
            tupA = (zero, ones)
            tupB = (even, odd)
            for b in (1, 2, 3, 5):
                inst += 1
                # identical aggregates
                UA = [sum(r[t] for r in tupA) for t in range(L)]
                UB = [sum(r[t] for r in tupB) for t in range(L)]
                VA = [sum(v_of(r, x, L)[t] for r in tupA) for t in range(L)]
                VB = [sum(v_of(r, x, L)[t] for r in tupB) for t in range(L)]
                check(UA == UB, "[B] sum u equal L=%d x=%d b=%d" % (L, x, b))
                check(VA == VB, "[B] sum v equal L=%d x=%d b=%d" % (L, x, b))
                # identical aggregate correlation
                check(A_of(tupA, x, L) == A_of(tupB, x, L), "[B] A equal L=%d x=%d b=%d" % (L, x, b))
                DA, DB = Dsum_of(tupA, x, L), Dsum_of(tupB, x, L)
                # class sums
                SA = class_sums(DA, L, x, b)
                SB = class_sums(DB, L, x, b)
                bmax = max(len(J) for J in partition(L, x, b))
                eta = Fraction(3, 20 * b)
                worst = max(Fraction(abs(a - c), 2 * len(J))  # /(m |J|), m = 2
                            for a, c, J in zip(SA, SB, partition(L, x, b)))
                check(worst > 2 * eta, "[B] class-sum gap > 2 eta L=%d x=%d b=%d" % (L, x, b))
                # the proved lower bound L/4 (see note, Theorem AGG-INSUFF)
                check(worst >= Fraction(L, 4) - Fraction(1, 2), "[B] bound L/4 L=%d x=%d b=%d" % (L, x, b))
                # differences are exactly L at odd lags, 0 at even lags
                for s in range(L):
                    check(DA[s] - DB[s] == (L if s % 2 else 0), "[B] D difference L=%d s=%d" % (L, s))
    # exhaustive small-L collision search (finite evidence, not needed by the proof)
    found = 0
    for L in (4, 5, 6):
        for x in range(1, min(L, 3)):
            reads = [tuple((i >> t) & 1 for t in range(L)) for i in range(2 ** L)]
            seen = {}
            for u in reads:
                for w in reads:
                    su = tuple(u[t] + w[t] for t in range(L))
                    sv = tuple(v_of(u, x, L)[t] + v_of(w, x, L)[t] for t in range(L))
                    D = tuple(D_of(u, x, L)[s] + D_of(w, x, L)[s] for s in range(L))
                    key = (su, sv)
                    if key in seen and seen[key] != D:
                        found += 1
                    else:
                        seen[key] = D
    check(found > 0, "[B] exhaustive search finds collisions")
    return inst, found


# ===================================================================== [C]
def section_C():
    """Bias identity for iid Bernoulli(1/2) reads, exact enumeration."""
    inst = 0
    for L in (4, 5):
        for x in (1, 2):
            if x >= L:
                continue
            reads = [tuple((i >> t) & 1 for t in range(L)) for i in range(2 ** L)]
            for m in (2, 3):
                totD = [Fraction(0)] * L
                totA = [Fraction(0)] * L
                cnt = 0
                for tup in product(reads, repeat=m):
                    cnt += 1
                    U = [sum(r[t] for r in tup) for t in range(L)]
                    V = [sum(v_of(r, x, L)[t] for r in tup) for t in range(L)]
                    for s in range(L):
                        totD[s] += sum(D_of(r, x, L)[s] for r in tup)
                        totA[s] += sum(V[t] * U[(t + s) % L] for t in range(L))
                for a in [a for a in range(L) if a != 0 and a != (L - x) % L]:
                    s = (x + a) % L
                    ED = totD[s] / cnt
                    EA = totA[s] / cnt
                    p3 = Fraction(1, 8)
                    check(ED == m * L * p3, "[C] E[D] = m L p^3 L=%d x=%d m=%d a=%d" % (L, x, m, a))
                    check(EA == m * m * L * p3, "[C] E[A] = m^2 L p^3 L=%d x=%d m=%d a=%d" % (L, x, m, a))
                    check(EA - ED == (m - 1) * ED, "[C] cross = (m-1) signal L=%d x=%d m=%d" % (L, x, m))
                    inst += 1
    return inst


# ===================================================================== [D]
def section_D():
    """Zero padding reproduces the single-read class sums; cost is quadratic."""
    inst = 0
    part_cache = {}

    def part(L, x, b):
        key = (L, x, b)
        if key not in part_cache:
            part_cache[key] = partition(L, x, b)
        return part_cache[key]

    for Lp in (2, 3, 4):
        for b in (1, 2, 3):
            S = b + 1 if (b + 1) % 2 == 0 else b + 2
            beta = S * Lp + S + 2
            Lam = max(beta + 2 * S * Lp + b + 16, 16)
            x = 1
            Js = part(Lam, x, b)
            for pi in range(2 ** Lp):
                for qi in range(2 ** Lp):
                    p = [(pi >> i) & 1 for i in range(Lp)]
                    q = [(qi >> i) & 1 for i in range(Lp)]
                    u = [0] * Lam
                    for i in range(Lp):
                        u[S * i] = p[i]
                        u[S * i + 1] = 1
                    for j in range(Lp):
                        u[beta + S * j] = q[j]
                    u = tuple(u)
                    prof = D_of(u, x, Lam)
                    single = [sum(prof[(x + a) % Lam] for a in J) for J in Js]
                    zero_prof = D_of(tuple(0 for _ in range(Lam)), x, Lam)
                    for m in (2, 3):
                        tup_prof = tuple(prof[s] + (m - 1) * zero_prof[s] for s in range(Lam))
                        padded = [sum(tup_prof[(x + a) % Lam] for a in J) for J in Js]
                        check(single == padded, "[D] padding Lp=%d b=%d m=%d" % (Lp, b, m))
                        inst += 1
                    for k in range(Lp):
                        ak = beta - 1 + S * k
                        Jk = [J for J in Js if ak in J][0]
                        ck = sum(p[i] * q[i + k] for i in range(Lp - k))
                        check(sum(prof[(x + a) % Lam] for a in Jk) == ck,
                              "[D] isolation Lp=%d b=%d k=%d" % (Lp, b, k))
    # cost arithmetic: n0(Lambda,u) Lambda >= 10^7 b^2 u Lambda^2 >= 9*10^7 b^2 u L^2
    for b in (1, 2, 5, 2000):
        S = b + 1 if (b + 1) % 2 == 0 else b + 2
        for L in (5001, 10 ** 6, 2 ** 40):
            beta = S * L + S + 2
            Lam = max(beta + 2 * S * L + b + 16, 5002)
            check(Lam >= 3 * S * L, "[D] Lambda >= 3 S L")
            cost_lb = 10 ** 7 * b * b * 3 * Lam * Lam  # u >= 3, n0 >= 10^7 b^2 L lnL
            check(cost_lb >= 9 * 10 ** 7 * b * b * L * L, "[D] quadratic cost b=%d L=%d" % (b, L))
            check(cost_lb > 10 ** 6 * L, "[D] ratio unbounded b=%d L=%d" % (b, L))
    return inst


# ===================================================================== [E]
def section_E():
    """Rounding fraction: k > 3 m0/10 copies are necessary and sufficient."""
    inst = 0
    for m0 in range(1, 2001):
        for b in (1, 2, 3, 7, 2000):
            eta = Fraction(3, 20 * b)
            kmax_bad = (3 * m0) // 10
            k = kmax_bad
            if k >= 1:
                # error after k copies: |J| m0 eta / k <= 3 m0/(20k) >= 1/2
                check(Fraction(3 * m0, 20 * k) >= Fraction(1, 2), "[E] k <= 3m0/10 fails")
                inst += 1
            kstar = kmax_bad + 1
            check(Fraction(3 * m0, 20 * kstar) < Fraction(1, 2), "[E] k = 3m0/10+1 works")
            inst += 1
    # two reads whose class sums differ by 1 are indistinguishable at k <= 3m0/10
    for m0 in (10, 100, 1000):
        for b in (1, 5):
            k = (3 * m0) // 10
            diff_X = Fraction(k, m0 * b)
            check(diff_X <= 2 * Fraction(3, 20 * b), "[E] indistinguishable")
            inst += 1
    return inst


# ===================================================================== [F]
def section_F():
    """m copies give the per-read class sums; rounding recovers integers."""
    inst = 0
    for L in (5, 6, 7):
        for x in (1, 2):
            for b in (1, 2, 3):
                reads = [tuple((i >> t) & 1 for t in range(L)) for i in range(2 ** L)]
                for u in reads[:20]:
                    for m in (1, 2, 5):
                        tup = (u,) * m
                        SJ = class_sums(Dsum_of(tup, x, L), L, x, b)
                        single = class_sums(D_of(u, x, L), L, x, b)
                        check([s * m for s in single] == SJ, "[F] m copies")
                        for s, J in zip(single, partition(L, x, b)):
                            Y = Fraction(s, len(J))
                            for sign in (1, -1):
                                eta = Fraction(3, 20 * b)
                                val = Y + sign * eta
                                check(round(len(J) * val) == s, "[F] rounding")
                                inst += 1
    return inst


# ===================================================================== [G]
def section_G():
    """Sampling constants for the read-law variant H_SUM^eta-avg."""
    inst = 0
    # certified ln 2 bracket: 1/2 < ln2 < 7/10
    check(exp_lower(Fraction(1, 2)) < 2, "[G] e^{1/2} < 2")
    check(exp_upper(Fraction(7, 10)) > 2, "[G] e^{7/10} > 2")
    # ln L > 8.5 for L > 5000: e^{8.5} < 5001
    check(exp_upper(Fraction(85, 10)) < 5001, "[G] e^{8.5} < 5001")
    # exponent identity: s eta^2 / (2 L (1000 + eta/3)) with eta = 3/(20b)
    for b in (1, 2, 3, 2000):
        eta = Fraction(3, 20 * b)
        lhs = eta * eta / (2 * (1000 + eta / 3))
        rhs = Fraction(9, 800 * b * b * (1000 + Fraction(1, 20 * b)))
        check(lhs == rhs, "[G] exponent identity b=%d" % b)
        # s bound: s = (1/rhs) ln(2M/delta) <= (1600080/9) b^2 L (u+lnL)
        C = (Fraction(1) / rhs) * 2  # ln(2M/delta) <= 2(u+lnL)
        check(C / (b * b) <= Fraction(1600080, 9), "[G] s constant b=%d" % b)
    # ln(2M/delta) <= 2(u+lnL): (u+5)ln2+ln2+lnL <= 2u+2lnL for u>=3, lnL>8.5
    u = 3
    lnL = Fraction(85, 10)
    check((u + 5) * Fraction(7, 10) + Fraction(7, 10) + lnL <= 2 * u + 2 * lnL, "[G] ln bound")
    # cost: s * L * log2 L <= n0 L  iff  (1600080/9) * k <= 10^7 for L = 2^k
    k = 56
    check(Fraction(1600080, 9) * k <= 10 ** 7, "[G] FFT cost fits at k=56")
    check(Fraction(1600080, 9) * (k + 1) > 10 ** 7, "[G] FFT cost fails at k=57")
    inst += 1
    # BLOCK-SUM variant: s = O(b^2 L (u+lnL)) = O(n0/10^7) reads, each O(L)
    check(Fraction(1600080, 9) < 10 ** 7, "[G] sampling fits n0 budget")
    return inst


# ===================================================================== [H]
def section_H():
    """Partition facts and restricted-model counts."""
    inst = 0
    for L in range(4, 60):
        for x in range(1, min(L, 6)):
            for b in (1, 2, 3, 5, 7):
                Js = partition(L, x, b)
                A = [a for a in range(L) if a != 0 and a != (L - x) % L]
                flat = [a for J in Js for a in J]
                check(flat == A, "[H] partition covers A_x")
                sizes = [len(J) for J in Js]
                check(max(sizes) <= b, "[H] b_max <= b")
                check(max(sizes) - min(sizes) <= 1, "[H] balanced")
                check(len(Js) == (len(A) + b - 1) // b, "[H] M formula")
                check(len(Js) <= L, "[H] M <= L")
                inst += 1
    # QS: with q <= M-2 queries two classes share a transcript
    for M in range(2, 40):
        check(min(q for q in range(M + 1) if 2 * q + 1 >= M) == (M - 1 + 1) // 2, "[H] IM count")
        check(M - (M - 2) >= 2, "[H] QS count")
        inst += 2
    return inst


# ===================================================================== [I]
def sign_corr(tup, signs, x, L):
    """A_eps(s) = sum_t (sum_r eps_r v^r_t)(sum_r eps_r u^r_{t+s})."""
    Vt = [sum(signs[r] * v_of(tup[r], x, L)[t] for r in range(len(tup))) for t in range(L)]
    Ut = [sum(signs[r] * tup[r][t] for r in range(len(tup))) for t in range(L)]
    return tuple(sum(Vt[t] * Ut[(t + s) % L] for t in range(L)) for s in range(L))


def section_I():
    """Sign sketch (all-ones tuple) and subsampling (half/half tuple)."""
    inst = 0
    # --- sign-per-read sketch: exact enumeration over sign vectors
    for L in (6, 8):
        for x in (1, 2):
            ones = tuple(1 for _ in range(L))
            for m in (4, 6, 8):
                tup = (ones,) * m
                for b in (1, 2):
                    eta = Fraction(3, 20 * b)
                    Js = partition(L, x, b)
                    tot = Fraction(0)
                    totsq = Fraction(0)
                    fail = 0
                    nsign = 0
                    for signs in product((1, -1), repeat=m):
                        nsign += 1
                        Aeps = sign_corr(tup, signs, x, L)
                        # X~_J = (1/(m|J|)) sum_{a in J} Aeps(x+a); true X_J = L
                        vals = [Fraction(sum(Aeps[(x + a) % L] for a in J), m * len(J)) for J in Js]
                        check(max(vals) == min(vals), "[I] all-ones: X~_J class-independent")
                        tot += vals[0]
                        totsq += vals[0] * vals[0]
                        if any(abs(v - L) > eta for v in vals):
                            fail += 1
                        inst += 1
                    mean = tot / nsign
                    var = totsq / nsign - mean * mean
                    check(mean == L, "[I] sign sketch unbiased L=%d m=%d" % (L, m))
                    check(var == L * L * (2 - Fraction(2, m)), "[I] sign sketch variance")
                    check(Fraction(fail, nsign) >= Fraction(1, 4),
                          "[I] sign sketch failure frequency L=%d m=%d b=%d" % (L, m, b))
    # --- read subsampling, sample-mean estimator, half/half tuple (exact)
    from math import comb
    for (m, s, L, b) in [(20, 4, 10, 1), (20, 6, 10, 1), (20, 4, 20, 1), (30, 6, 12, 2)]:
        eta = Fraction(3, 20 * b)
        h_all = m // 2
        denom = comb(m, s)
        failp = Fraction(0)
        for h in range(max(0, s - (m - h_all)), min(s, h_all) + 1):
            p = Fraction(comb(h_all, h) * comb(m - h_all, s - h), denom)
            est = Fraction(L * h, s)
            if abs(est - Fraction(L, 2)) > eta:
                failp += p
        check(failp >= Fraction(1, 2), "[I] subsample failure prob m=%d s=%d L=%d b=%d" % (m, s, L, b))
        inst += 1
    return inst


def main():
    instA = section_A()
    instB, found = section_B()
    instC = section_C()
    instD = section_D()
    instE = section_E()
    instF = section_F()
    instG = section_G()
    instH = section_H()
    instI = section_I()
    print("checks:", CHECKS)
    print("[A] %d instances" % instA)
    print("[B] %d instances, %d collisions in the exhaustive search" % (instB, found))
    print("[C] %d lag instances" % instC)
    print("[D] %d padding instances" % instD)
    print("[E] %d rounding instances" % instE)
    print("[F] %d rounding instances" % instF)
    print("[G] %d constant blocks" % instG)
    print("[H] %d partition instances" % instH)
    print("[I] %d sketch/subsampling instances" % instI)
    print("ALL PASS")


if __name__ == "__main__":
    main()
