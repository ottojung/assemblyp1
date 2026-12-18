#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x10-o7-sparse-506.md.

Written for the audit; no code is shared with the packet verifier
verify_506_x10_o7_sparse.py or with any other 506 verifier.  Standard library
only; integers and Fractions; no randomness; no floating point in any
decision (floats appear only in printed displays of exact rationals).

Blocks:
  [A] the read law from a full four-letter enumeration of every read (the true
      substitution kernel, an explicit truth window and window) against the
      coefficient formula; the cyclic window profiles; the second difference;
      the mean identity E_x[T_w] = p_x(w); the far pushforward exponent.
  [B] Lemma 2.1: exact stochastic domination Bin(L-d,1/20) <= k and
      k <= Bin(L-d,1/20) + d, by CDF comparison.
  [C] the far mass at L = 1000 for both truths; the displayed digits.
  [D] T_L = P_0(K+1) point-mass Chernoff; n_L T_L at 67603, 70000, 80000 as
      exact integer comparisons; the boundary monotonicity; n_L T_L at 50000.
  [E] the atom sums sum_j 59^{-j} P_d(K+1+j): the rational constants, the
      exact per-d sums at sample L, and the failure of the 103/100 bound at
      L = 10, 25 (the L >= 5000 domain of the lemma).
  [F] the quantile criterion on toy laws, exhaustively.
  [G] the (W) evidence: exact maxima of L|p_g(j)/p_S(j)-1| over the stated
      range, and the maxima over the shorter range that reproduces the note's
      displayed values.
  [H] the width-L spectrum: exact masses and gap, brute force at L = 4,5,
      the top-lag cell, the z^2 coefficient, the 594 threshold, the second
      moment and the 484 certificate.

Usage:
  python3 verify_506_x10_o7_sparse_audit.py [--long] [--only=A,C,H]
"""
import itertools
import sys
import time
from fractions import Fraction
from math import comb

CHECKS = [0]
FAILS = []

KERNEL = {"A": Fraction(19, 20), "C": Fraction(1, 60), "G": Fraction(1, 60),
          "T": Fraction(1, 60)}
LETTERS = ("A", "C", "G", "T")


def check(name, cond):
    CHECKS[0] += 1
    if not cond:
        FAILS.append(name)
        print("FAIL: " + name)


def section(tag, title):
    print("[%s] %s" % (tag, title))


# ------------------------------------------------------------ exact brackets
def _atanh_bracket(x, terms):
    """(lo, hi) with lo <= atanh(x) <= hi, 0 <= x < 1."""
    total = Fraction(0)
    power = x
    for j in range(terms):
        total += power / (2 * j + 1)
        power *= x * x
    rest = power / ((2 * terms + 1) * (1 - x * x))
    return total - rest, total + rest


def ln_bracket(r, terms=26):
    """(lo, hi) with lo <= ln(r) <= hi for a positive Fraction r."""
    if r <= 0:
        raise ValueError("ln of nonpositive")
    shift = 0
    while r >= 2:
        r /= 2
        shift += 1
    while r < 1:
        r *= 2
        shift -= 1
    l2 = _atanh_bracket(Fraction(1, 3), terms)
    l2lo, l2hi = 2 * l2[0], 2 * l2[1]
    slo, shi = _atanh_bracket((r - 1) / (r + 1), terms)
    slo, shi = 2 * slo, 2 * shi
    if shift >= 0:
        return slo + shift * l2lo, shi + shift * l2hi
    return slo + shift * l2hi, shi + shift * l2lo


def divergence_bracket(p, q=Fraction(1, 20), terms=26):
    """(lo, hi) for D(p || q)."""
    if p <= 0:
        return ln_bracket(1 / (1 - q), terms)
    if p >= 1:
        return ln_bracket(1 / q, terms)
    a = ln_bracket(p / q, terms)
    b = ln_bracket((1 - p) / (1 - q), terms)
    lo = p * a[0] + (1 - p) * b[0]
    hi = p * a[1] + (1 - p) * b[1]
    return min(lo, hi), max(lo, hi)


def exp_neg_upper(v, m=64):
    """A rational upper bound of exp(-v) for v >= 0: exp(-v) <= (1+v/m)^-m."""
    return Fraction(1) / (1 + v / m) ** m


# ------------------------------------------------------------ the read law
def pd_coeff(L, d, k):
    """P_d(k) = [z^k] (19+z)^(L-d) (1+59z)^d / (20^(L-d) 60^d), integers."""
    poly = _poly(L, d)
    if k < 0 or k >= len(poly):
        return Fraction(0)
    return Fraction(poly[k], 20 ** (L - d) * 60 ** d)


def _mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def profile(x, w):
    """p_x(d) = fraction of cyclic starts at Hamming distance d from w."""
    h = len(x)
    L = len(w)
    counts = {}
    for v in range(h):
        d = sum(1 for i in range(L) if x[(v + i) % h] != w[i])
        counts[d] = counts.get(d, 0) + 1
    return {d: Fraction(c, h) for d, c in counts.items()}


def law_k(x, w):
    """law_x(k) = sum_d p_x(d) P_d(k)."""
    L = len(w)
    prof = profile(x, w)
    return {k: sum(p * pd_coeff(L, d, k) for d, p in prof.items())
            for k in range(L + 1)}


def pair(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def windows(L):
    return ["A" * L, "C" + "A" * (L - 2) + "C", "C" + "A" * (L - 1),
            "A" * (L - 1) + "C"]


def clean_mass(x, w):
    h = len(x)
    L = len(w)
    return Fraction(sum(1 for v in range(h)
                        if all(x[(v + i) % h] == w[i] for i in range(L))), h)


def binom_pmf(L, q, k):
    return comb(L, k) * q ** k * (1 - q) ** (L - k)


def tail_sum(law, v):
    return sum(p for k, p in (law.items() if hasattr(law, "items") else law)
               if k >= v)


def cdf(law, v):
    return sum(p for k, p in (law.items() if hasattr(law, "items") else law)
               if k <= v)


# ------------------------------------------------------------ blocks
def block_A():
    section("A", "read law from four-letter enumeration, profiles, mean identity")
    for L in (4, 5):
        w = "A" * L
        for d in range(L + 1):
            x = "A" * (L - d) + "C" * d
            brute = {}
            for Y in itertools.product(LETTERS, repeat=L):
                pr = Fraction(1)
                for i in range(L):
                    pr *= Fraction(19, 20) if Y[i] == x[i] else Fraction(1, 60)
                k = sum(1 for i in range(L) if Y[i] != w[i])
                brute[k] = brute.get(k, Fraction(0)) + pr
            for k in range(L + 1):
                check("A read law L=%d d=%d k=%d" % (L, d, k),
                      brute.get(k, Fraction(0)) == pd_coeff(L, d, k))
    for L in range(2, 13):
        S, g = pair(L)
        for i, w in enumerate(windows(L)):
            ps, pg = profile(S, w), profile(g, w)
            m = 2 * L + 12
            diff = {d: pg.get(d, 0) - ps.get(d, 0) for d in set(ps) | set(pg)}
            want = ({0: Fraction(1, m), 1: Fraction(-2, m), 2: Fraction(1, m)}
                    if i <= 1 else
                    {0: Fraction(-1, m), 1: Fraction(2, m), 2: Fraction(-1, m)})
            check("A second difference L=%d w=%d" % (L, i),
                  {d: v for d, v in diff.items() if v != 0} == want)
    for L in range(4, 9):
        S, g = pair(L)
        K = L // 25
        for x, name in ((S, "S"), (g, "g")):
            for i, w in enumerate(windows(L)):
                law = law_k(x, w)
                mean = sum(p * Fraction(59, 56) ** L * Fraction(-1, 59) ** k
                           for k, p in law.items())
                check("A mean identity L=%d %s w=%d" % (L, name, i),
                      mean == clean_mass(x, w))
                if i == 0:
                    for k in range(K + 1, L + 1):
                        check("A far exponent L=%d %s k=%d" % (L, name, k),
                              (Fraction(59, 56) ** L * Fraction(-1, 59) ** k)
                              / (Fraction(59, 56) ** L / Fraction(59) ** (K + 1))
                              == (-1) ** k * Fraction(59) ** (K + 1 - k))


def block_B():
    section("B", "Lemma 2.1 stochastic domination, exact CDF")
    for L in (4, 5, 6):
        for d in range(L + 1):
            law = {k: pd_coeff(L, d, k) for k in range(L + 1)}
            low = {k: binom_pmf(L - d, Fraction(1, 20), k) for k in range(L - d + 1)}
            high = {}
            for k, p in low.items():
                high[k + d] = high.get(k + d, Fraction(0)) + p
            for v in range(-1, L + 1):
                check("B lower domination L=%d d=%d v=%d" % (L, d, v),
                      cdf(law, v) <= cdf(low, v))
                check("B upper domination L=%d d=%d v=%d" % (L, d, v),
                      cdf(law, v) >= cdf(high, v))


def block_C():
    section("C", "far mass at L = 1000")
    L = 1000
    K = L // 25
    S, g = pair(L)
    w = "A" * L
    for x, name in ((S, "S"), (g, "g")):
        law = law_k(x, w)
        near = sum(p for k, p in law.items() if k <= K)
        far = 1 - near
        dlo, _ = divergence_bracket(Fraction(K, L))
        check("C near mass Chernoff %s" % name,
              near <= exp_neg_upper(L * dlo))
        check("C far mass > 9/10 %s" % name, far > Fraction(9, 10))
        check("C far mass <= 1 %s" % name, far <= 1)
        shown = (far * 10 ** 6).numerator // (far * 10 ** 6).denominator
        if name == "S":
            check("C displayed digits 938884", shown == 938884)
        print("    %s: far mass at L=1000 = %.6f" % (name, float(far)))


def block_D():
    section("D", "entrance pmf and the sparsity thresholds")
    for L in (4, 100, 465, 600, 1000, 2000):
        p = Fraction(L // 25 + 1, L)
        dlo, _ = divergence_bracket(p)
        check("D T_L point-mass Chernoff L=%d" % L,
              binom_pmf(L, Fraction(1, 20), L // 25 + 1) <= exp_neg_upper(L * dlo))

    def nL(L, C0=1):
        B = 2 * L + 12
        return 4 * C0 * B ** 4 * (B + 3)

    def TL_times(L):
        K = L // 25
        return Fraction(comb(L, K + 1) * 19 ** (L - K - 1), 20 ** L)

    for L, bound in ((67603, Fraction(1)), (70000, Fraction(1, 5)),
                     (80000, Fraction(1, 10 ** 5))):
        check("D n_L T_L <= %s at %d" % (bound, L), nL(L) * TL_times(L) <= bound)
    # monotonicity at the boundary: D(p) >= D(1/25) - |p-1/25| (|D'| <= 1
    # on [1/30,1/20]), so n_L T_L <= 5121 L^5 exp(1-L/888) <= at L0
    check("D D(1/25||1/20) >= 1/888",
          divergence_bracket(Fraction(1, 25))[0] >= Fraction(1, 888))
    check("D |D'| <= 1 on [1/30,1/20]",
          ln_bracket(Fraction(19, 29))[0] >= -1
          and ln_bracket(Fraction(29, 19))[1] <= 1)
    for L in (67603, 70000, 10 ** 6):
        check("D boundary derivative L=%d" % L,
              Fraction(1, 888) - Fraction(5, L) - Fraction(2, 2 * L + 12) > 0)
    check("D derivative increasing", Fraction(5, 67603 ** 2)
          + Fraction(4, (2 * 67603 + 12) ** 2) > 0)
    check("D 67603 >= 4440", 67603 >= 5 * 888)
    for L, bound in ((67603, Fraction(1)), (70000, Fraction(1, 5)),
                     (80000, Fraction(1, 10 ** 5))):
        check("D envelope <= %s at %d" % (bound, L),
              exp_neg_upper(Fraction(L, 888) - 1, 8192) * 5121 * L ** 5 <= bound)
    v = nL(50000) * TL_times(50000)
    check("D n_L T_L at 50000 displays 0.157",
          Fraction(157, 1000) <= v < Fraction(158, 1000))
    print("    n_L T_L at L=50000 = %.6f" % float(v))


def _poly(L, d):
    key = (L, d)
    if key not in _POLY_CACHE:
        poly = [1]
        for _ in range(L - d):
            poly = _mul(poly, [19, 1])
        for _ in range(d):
            poly = _mul(poly, [1, 59])
        _POLY_CACHE[key] = poly
    return _POLY_CACHE[key]


_POLY_CACHE = {}


def atom_sums(L):
    """sum_j 59^-j P_d(K+1+j) / T_L for d = 0..3 (exact)."""
    K = L // 25
    T = pd_coeff(L, 0, K + 1)
    out = []
    for d in range(4):
        poly = _poly(L, d)
        den = 20 ** (L - d) * 60 ** d
        total = Fraction(0)
        for j in range(0, L - K):
            k = K + 1 + j
            if k < len(poly):
                total += Fraction(poly[k], den) / 59 ** j
        out.append(total / T)
    return out


def block_E(long=False):
    section("E", "the atom sums and the 103/100 constant")
    check("E d=0 constant 1121/1096 <= 1.023",
          Fraction(1121, 1096) <= Fraction(1023, 1000))
    check("E d>=1 constant (9/10)(1180/1153) <= 1.023",
          Fraction(9, 10) * Fraction(1180, 1153) <= Fraction(1023, 1000))
    for L in (25, 100, 465, 600, 1000):
        check("E P_0 ratio <= 25/19 L=%d" % L,
              L - L // 25 - 1 <= 25 * (L // 25 + 2))
    sums = atom_sums(10)
    check("E G_1 at L=10 exceeds 9/10",
          pd_coeff(10, 1, 1) / pd_coeff(10, 0, 1) > Fraction(9, 10))
    check("E 103/100 fails at L=10", max(sums) > Fraction(1023, 1000))
    sums25 = atom_sums(25)
    check("E 103/100 fails at L=25", max(sums25) > Fraction(1023, 1000))
    for L in (60, 100, 465):
        check("E 103/100 holds at L=%d" % L,
              max(atom_sums(L)) <= Fraction(1023, 1000))
    for d in range(4):
        check("E G_d <= 9/10 at L=5000 d=%d" % d,
              d == 0 or pd_coeff(5000, d, 200 + 1) / pd_coeff(5000, 0, 201)
              <= Fraction(9, 10))
    if long:
        check("E 103/100 holds at L=5000 (long)",
              max(atom_sums(5000)) <= Fraction(1023, 1000))


def tail_values(law):
    return {sum(p for v, p in law if v >= ell) for ell in
            sorted({v for v, _ in law}) | {max(v for v, _ in law) + 1}}


def witness_exists(law_g, law_s):
    cands = sorted({v for v, _ in law_g} | {v for v, _ in law_s})
    cands.append(cands[-1] + 1)
    return any(tail_sum(law_g, ell) >= Fraction(7, 8)
               and tail_sum(law_s, ell) <= Fraction(1, 8) for ell in cands)


def quantile_criterion(law_g, law_s):
    ug = max([v for v in {v for v, _ in law_g}
              if tail_sum(law_g, v) >= Fraction(7, 8)], default=None)
    vals = sorted({v for v, _ in law_s})
    vs = vals[-1] + 1
    for v in vals:
        if tail_sum(law_s, v) <= Fraction(1, 8):
            vs = min(vs, v)
    return ug is not None and ug >= vs


def quantile_criterion_inf(law_g, law_s):
    """The literal min/inf reading of the note's v_S (no +1 convention)."""
    ug = max([v for v in {v for v, _ in law_g}
              if tail_sum(law_g, v) >= Fraction(7, 8)], default=None)
    vals = sorted({v for v, _ in law_s})
    vs = vals[-1]
    for v in vals:
        if tail_sum(law_s, v) <= Fraction(1, 8):
            vs = min(vs, v)
    return ug is not None and ug >= vs


def block_F():
    section("F", "quantile criterion on toy laws")
    toys = [
        ([(0, Fraction(1, 2)), (1, Fraction(1, 2))],
         [(0, Fraction(1, 4)), (1, Fraction(3, 4))]),
        ([(0, Fraction(1, 4)), (1, Fraction(3, 4))],
         [(0, Fraction(1, 2)), (1, Fraction(1, 2))]),
        ([(0, Fraction(1, 2)), (1, Fraction(1, 2))],
         [(0, Fraction(1, 2)), (1, Fraction(1, 2))]),
        ([(0, Fraction(1, 10)), (1, Fraction(9, 10))],
         [(0, Fraction(9, 10)), (1, Fraction(1, 10))]),
        ([(0, Fraction(3, 4)), (1, Fraction(1, 4))],
         [(0, Fraction(1, 8)), (1, Fraction(7, 8))]),
        ([(1, Fraction(1))], [(0, Fraction(1))]),
        ([(0, Fraction(1, 3)), (2, Fraction(2, 3))],
         [(1, Fraction(1, 2)), (3, Fraction(1, 2))]),
        ([(0, Fraction(7, 8)), (5, Fraction(1, 8))],
         [(4, Fraction(1, 8)), (5, Fraction(7, 8))]),
    ]
    for i, (lg, ls) in enumerate(toys):
        check("F toy %d criterion = quantile" % i,
              witness_exists(lg, ls) == quantile_criterion(lg, ls))
    check("F positive instance", any(witness_exists(a, b) for a, b in toys))
    check("F negative instance", any(not witness_exists(a, b) for a, b in toys))
    # v_S can be an infimum that is not attained: the literal min reading of
    # the note's definition is then unsound; the max+1 convention is correct.
    lg = [(0, Fraction(1, 8)), (1, Fraction(7, 8))]
    ls = [(0, Fraction(1, 4)), (1, Fraction(3, 4))]
    check("F infimum toy: no witness", not witness_exists(lg, ls))
    check("F infimum toy: max+1 convention correct",
          not quantile_criterion(lg, ls))
    check("F infimum toy: literal min reading unsound",
          quantile_criterion_inf(lg, ls))


def intensity_max(L, jmax=None):
    K = L // 25
    m = 2 * L + 12
    if jmax is None:
        jmax = min(L - K - 1, 4 * L)
    best = Fraction(0)
    at = None
    for j in range(0, jmax + 1):
        k = K + 1 + j
        ps = (Fraction(12, m) * pd_coeff(L, 0, k)
              + Fraction(2 * L, m) * pd_coeff(L, 1, k))
        pg = (Fraction(13, m) * pd_coeff(L, 0, k)
              + Fraction(2 * L - 2, m) * pd_coeff(L, 1, k)
              + Fraction(1, m) * pd_coeff(L, 2, k))
        r = abs(L * (pg / ps - 1))
        if r > best:
            best, at = r, j
    return best, at


def block_G():
    section("G", "(W) evidence maxima")
    repaired = {10: 8596, 25: 8751, 60: 8813, 100: 8831, 200: 8845}
    displayed = {10: 7515, 25: 8344, 60: 8648, 100: 8733, 200: 8796}
    for L in (10, 25, 60, 100, 200):
        best, at = intensity_max(L)
        shown = (best * 1000).numerator // (best * 1000).denominator
        check("G true maximum at L=%d is %d/1000" % (L, repaired[L]),
              shown == repaired[L])
        short, at2 = intensity_max(L, L - L // 25 - 2)
        shown2 = ((short * 1000 + Fraction(1, 2)).numerator
                  // ((short * 1000 + Fraction(1, 2)).denominator))
        check("G note's value at L=%d is the j<=L-K-2 maximum" % L,
              shown2 == displayed[L])
        print("    L=%d: max over stated range %.6f at j=%d; over j<=L-K-2 %.6f"
              % (L, float(best), at, float(short)))


def noisy_pair(L, w):
    S, g = pair(L)
    qS = sum(p * Fraction(19, 20) ** (L - d) * Fraction(1, 60) ** d
             for d, p in profile(S, w).items())
    qg = sum(p * Fraction(19, 20) ** (L - d) * Fraction(1, 60) ** d
             for d, p in profile(g, w).items())
    return qS, qg


def brute_width(L):
    """Full enumeration over reads: (q_S, q_g, E_S[T^2], E_g[T^2]) at A^L."""
    w = "A" * L
    out = []
    for x in pair(L):
        h = len(x)
        q = Fraction(0)
        e2 = Fraction(0)
        for v in range(h):
            content = [x[(v + i) % h] for i in range(L)]
            for Y in itertools.product(LETTERS, repeat=L):
                pr = Fraction(1)
                for i in range(L):
                    pr *= (Fraction(19, 20) if Y[i] == content[i]
                           else Fraction(1, 60))
                k = sum(1 for i in range(L) if Y[i] != w[i])
                T = Fraction(59, 56) ** L * Fraction(-1, 59) ** k
                if Y == tuple(w):
                    q += pr / h
                e2 += pr / h * T * T
        out.append((q, e2))
    return out


def block_H():
    section("H", "width-L spectrum")
    A = Fraction(19, 20) + Fraction(1, 20 * 59 ** 2)
    B = Fraction(59, 60) + Fraction(1, 60 * 59 ** 2)
    Vpp = Fraction(3481, 3136) * A
    for L in range(4, 13):
        m = 2 * L + 12
        qS, qg = noisy_pair(L, "A" * L)
        check("H q_S closed L=%d" % L,
              qS == Fraction(2 * (L + 342), 57 * m) * Fraction(19, 20) ** L)
        check("H q_g closed L=%d" % L,
              qg == Fraction(114 * L + 42124, 3249 * m) * Fraction(19, 20) ** L)
        check("H gap closed L=%d" % L,
              qg - qS == Fraction(3136, 3249) * Fraction(19, 20) ** L / m)
    for L in (4, 5):
        m = 2 * L + 12
        (qS, e2S), (qg, e2g) = brute_width(L)
        check("H brute q_S L=%d" % L, qS == noisy_pair(L, "A" * L)[0])
        check("H brute q_g L=%d" % L, qg == noisy_pair(L, "A" * L)[1])
        for e2, q, name in ((e2S, qS, "S"), (e2g, qg, "g")):
            prof = profile(pair(L)[0] if name == "S" else pair(L)[1], "A" * L)
            correct = Fraction(59, 56) ** (2 * L) * sum(
                p * A ** (L - d) * Fraction(1, 59) ** d for d, p in prof.items())
            noted = Fraction(59, 56) ** (2 * L) * sum(
                p * A ** (L - d) * B ** d for d, p in prof.items())
            check("H brute E[T^2] correct formula L=%d %s" % (L, name),
                  e2 == correct)
            check("H the note's B formula is false L=%d %s" % (L, name),
                  e2 != noted)
            check("H Var >= Vpp^L-1 L=%d %s" % (L, name),
                  e2 - q * q >= Vpp ** L - 1)
    for L in (5, 8):
        for d in range(4):
            exact = sum(pd_coeff(L, d, k) * Fraction(1, 59) ** (2 * k)
                        for k in range(L + 1))
            check("H per-d second moment L=%d d=%d" % (L, d),
                  exact == A ** (L - d) * Fraction(1, 59) ** d)
    L = 10
    m = 2 * L + 12
    E2 = Fraction(59, 56) ** (2 * L) * (
        Fraction(12, m) * A ** L + Fraction(2 * L, m) * A ** (L - 1)
        * Fraction(1, 59))
    check("H note's Var claim fails at L=10", E2 - Fraction(12, m) ** 2 < Vpp ** L - 1)
    for L in (2, 4, 10, 25, 60):
        S, g = pair(L)

        def cell(x):
            h = len(x)
            return sum(Fraction(1, h)
                       * (Fraction(19, 20) if x[v] == "C" else Fraction(1, 60))
                       * (Fraction(19, 20) if x[(v + L - 1) % h] == "C"
                          else Fraction(1, 60))
                       for v in range(h))

        qS, qg = cell(S), cell(g)
        check("H top-lag q_S L=%d" % L, qS == Fraction(L + 118, 3600 * (L + 6)))
        check("H top-lag q_g L=%d" % L, qg == Fraction(L + 1686, 3600 * (L + 6)))
        check("H top-lag gap L=%d" % L, qg - qS == Fraction(98, 225 * (L + 6)))
    for L in (6, 10, 100):
        m = 2 * L + 12
        qS = Fraction(2 * (L + 342), 57 * m) * Fraction(19, 20) ** L
        check("H q_S floor L=%d" % L,
              qS >= Fraction(19, 20) ** L * Fraction(1, 114))
    # z^2 coefficient: gap^2/(q_S(1-q_S)) <= 15.2 (19/20)^L / L^2
    lim = Fraction(3136, 3249) ** 2 * Fraction(57, 4)
    check("H z^2 limit constant < 15.2", lim < Fraction(152, 10))
    for L in range(2, 21):
        m = 2 * L + 12
        qS = Fraction(2 * (L + 342), 57 * m) * Fraction(19, 20) ** L
        gap = Fraction(3136, 3249) * Fraction(19, 20) ** L / m
        check("H z^2 bound exact L=%d" % L,
              gap * gap / (qS * (1 - qS))
              <= Fraction(152, 10) * Fraction(19, 20) ** L / L ** 2)
    m20 = 52
    qS20 = Fraction(2 * (20 + 342), 57 * m20) * Fraction(19, 20) ** 20
    check("H q_S at 20 < 0.09", qS20 < Fraction(9, 100))
    check("H z^2 chain constant",
          lim / (1 - qS20) <= Fraction(152, 10))
    for L in (594, 595, 1000, 50000):
        check("H noisy < 1 at L=%d" % L,
              Fraction(152, 10) * 5121 * L ** 3 * Fraction(19, 20) ** L < 1)
    check("H noisy threshold 593 fails",
          not (Fraction(152, 10) * 5121 * 593 ** 3 * Fraction(19, 20) ** 593 < 1))
    check("H noisy monotone from 59",
          (Fraction(60, 59)) ** 3 * Fraction(19, 20) <= 1)
    for L in range(2, 401):
        m = 2 * L + 12
        E2 = Fraction(59, 56) ** (2 * L) * (
            Fraction(12, m) * A ** L + Fraction(2 * L, m) * A ** (L - 1) * B)
        check("H Var lower bound L=%d" % L,
              E2 - Fraction(12, m) ** 2 >= Vpp ** L - 1)
    check("H proof step (2L/m)(B/A) >= 1 at 172",
          Fraction(2 * 172, 2 * 172 + 12) * (B / A) >= 1)
    L = 484
    m = 2 * L + 12
    check("H 484 certificate", 5121 * L ** 5 < m * m * (Vpp ** L - 1))
    check("H 484 monotone step", (Fraction(485, 484)) ** 5 <= Vpp)
    Delta2 = Fraction(3136, 3249) ** 2 * Fraction(19, 20) ** (2 * L) / m ** 2
    check("H z_dec exact at 484",
          Fraction(5121 * L ** 5) * Delta2 / (Vpp ** L - 1) < 1)
    # the crude chain with the exact Delta^2 from L = 162, and with
    # Delta^2 <= 1/m^2 from L = 559 (the next L fails in each case)
    def exact_chain(L):
        m = 2 * L + 12
        cL = Fraction(12, m) + Fraction(2 * L, m) / 59 / A
        d2 = Fraction(3136, 3249) ** 2 * Fraction(19, 20) ** (2 * L) / m ** 2
        return Fraction(5121 * L ** 5) * d2 < cL * Vpp ** L - 1

    def crude_chain(L):
        m = 2 * L + 12
        cL = Fraction(12, m) + Fraction(2 * L, m) / 59 / A
        return Fraction(5121 * L ** 5) < m * m * (cL * Vpp ** L - 1)

    check("H exact chain at 162", exact_chain(162))
    check("H exact chain fails at 161", not exact_chain(161))
    check("H crude chain at 559", crude_chain(559))
    check("H crude chain fails at 558", not crude_chain(558))
    first = None
    for L in range(2, 100):
        m = 2 * L + 12
        E2 = Fraction(59, 56) ** (2 * L) * (
            Fraction(12, m) * A ** L + Fraction(2 * L, m) * A ** (L - 1)
            * Fraction(1, 59))
        if E2 - Fraction(12, m) ** 2 < Vpp ** L - 1:
            first = L
            break
    check("H first failure of the note's Var claim at L=8", first == 8)
    print("    first L with Var < V''^L - 1: %s" % first)


def main(argv):
    only = None
    long = False
    for a in argv[1:]:
        if a == "--long":
            long = True
        elif a.startswith("--only="):
            only = set(a.split("=", 1)[1].split(","))
    t0 = time.time()
    blocks = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D),
              ("E", lambda: block_E(long)), ("F", block_F), ("G", block_G),
              ("H", block_H)]
    for tag, fn in blocks:
        if only is None or tag in only:
            fn()
    dt = time.time() - t0
    print("")
    if FAILS:
        print("FAILED: %d of %d checks" % (len(FAILS), CHECKS[0]))
        return 1
    try:
        import resource
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    except Exception:
        rss = float("nan")
    print("OK (%d exact checks) in %.1f s, peak RSS %.0f MB" % (CHECKS[0], dt, rss))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
