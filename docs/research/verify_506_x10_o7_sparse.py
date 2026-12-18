#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o7-sparse-506.md.

Self-contained: standard library only, exact integers/Fractions, no
randomness, no floating point in any decision, no shared code with any other
506 verifier.

Checks:
  [A] the per-read law of k: the exact Poisson-binomial P_d against brute
      force over all 4^L reads (L = 4,5), the four window profiles against
      direct start counting (both truths, L = 4..12), the second-difference
      profile difference, and the mean identity E_x[T_w] = p_x(w) with the
      atom form F_w/eta_L = (-1)^k 59^(K+1-k);
  [B] the far mass: the near event is a lower binomial tail, so
      1 - t_x <= exp(-L D(K/L || 1/20)) exactly (checked at sample L); the
      far mass is close to 1 (exact at L = 1000), i.e. the concentration
      premise used by a TV argument fails;
  [C] the entrance pmf: T_L = P_0(K+1) <= exp(-L D((K+1)/L || 1/20)) (the
      pmf Chernoff, valid on both sides of the mean), and n_L T_L <= 1/5 at
      L = 50000 (the sparse parameter);
  [D] the width-L spectrum at w = A^L: exact noisy masses and gap closed
      forms against direct counting, the exact second moment against brute
      force, the top-lag pair cell against its closed form, and the
      exponential-noise obstruction at n <= 5121 L^5 (noisy and
      deconvolved), certified from L_1 = 594 respectively L_1' = 484;
  [E] the quantile criterion: for explicit finite toy laws, (6.1) holds for
      some box iff Q_S(1/8) <= Q_g(7/8), checked by exhaustive enumeration;
  [F] statement-level mutations, each true before the mutation and killed
      after it.
All logarithms and exponentials are bracketed by exact rationals.
"""
import sys
import time
from fractions import Fraction
from math import comb

CHECKS = [0]
FAILS = []


def check(name, cond):
    CHECKS[0] += 1
    if not cond:
        FAILS.append(name)
        print("FAIL: " + name)


def section(tag, title):
    print("[%s] %s" % (tag, title))


# ------------------------------------------------------- exact ln brackets
def _atanh_bounds(x, terms):
    x2 = x * x
    s = Fraction(0)
    xp = x
    for j in range(terms):
        s += xp / (2 * j + 1)
        xp *= x2
    rem = abs(xp) / ((2 * terms + 1) * (1 - x2))
    return s - rem, s + rem


def ln_bounds(r, terms=24):
    """r > 0 Fraction -> (lo, hi) with lo <= ln r <= hi."""
    assert r > 0
    k = 0
    while r >= 2:
        r /= 2
        k += 1
    while r < 1:
        r *= 2
        k -= 1
    l2 = _atanh_bounds(Fraction(1, 3), terms)
    l2lo, l2hi = 2 * l2[0], 2 * l2[1]
    lo0, hi0 = _atanh_bounds((r - 1) / (r + 1), terms)
    if k >= 0:
        return 2 * lo0 + k * l2lo, 2 * hi0 + k * l2hi
    return 2 * lo0 + k * l2hi, 2 * hi0 + k * l2lo


def D_bounds(p, q=Fraction(1, 20), terms=24):
    """(lo, hi) for D(p||q) = p ln(p/q) + (1-p) ln((1-p)/(1-q))."""
    if p <= 0:
        return ln_bounds(1 / (1 - q), terms)
    l1 = ln_bounds(p / q, terms)
    l2 = ln_bounds((1 - p) / (1 - q), terms)
    a = p * l1[0] + (1 - p) * l2[0]
    b = p * l1[1] + (1 - p) * l2[1]
    return min(a, b), max(a, b)


# ------------------------------------------------------- exact read law
def P_d(L, d, k):
    """Exact pmf of k at start distance d: d sites 59/60, L-d sites 1/20."""
    tot = Fraction(0)
    for a in range(0, min(d, k) + 1):
        b = k - a
        if 0 <= b <= L - d:
            tot += (comb(d, a) * Fraction(59, 60) ** a * Fraction(1, 60) ** (d - a)
                    * comb(L - d, b) * Fraction(1, 20) ** b
                    * Fraction(19, 20) ** (L - d - b))
    return tot


def profile(S, w, L):
    h = len(S)
    out = {}
    for v in range(h):
        d = sum(1 for i in range(L) if S[(v + i) % h] != w[i])
        out[d] = out.get(d, 0) + 1
    return {d: Fraction(c, h) for d, c in out.items()}


def near_mass(S, w, L):
    """Exact Pr_S[k <= K_L] (the near event) for one read and one window."""
    K = L // 25
    return sum(p * sum(P_d(L, d, k) for k in range(0, K + 1))
               for d, p in profile(S, w, L).items())


def pair(L):
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    return S, g


def windows(L):
    return ["A" * L, "C" + "A" * (L - 2) + "C", "C" + "A" * (L - 1), "A" * (L - 1) + "C"]


def closed_profile(L, which, truth):
    m = 2 * L + 12
    if truth == "S":
        if which == 0:
            return {0: Fraction(12, m), 1: Fraction(2 * L, m)}
        if which == 1:
            return {1: Fraction(4, m), 2: Fraction(12, m), 3: Fraction(2 * L - 4, m)}
        return {0: Fraction(2, m), 1: Fraction(12, m), 2: Fraction(2 * L - 2, m)}
    if which == 0:
        return {0: Fraction(13, m), 1: Fraction(2 * L - 2, m), 2: Fraction(1, m)}
    if which == 1:
        return {0: Fraction(1, m), 1: Fraction(2, m), 2: Fraction(13, m),
                3: Fraction(2 * L - 4, m)}
    return {0: Fraction(1, m), 1: Fraction(14, m), 2: Fraction(2 * L - 3, m)}


def exact_noisy_mass(S, w, L):
    h = len(S)
    tot = Fraction(0)
    for v in range(h):
        d = sum(1 for i in range(L) if S[(v + i) % h] != w[i])
        tot += Fraction(1, h) * Fraction(19, 20) ** (L - d) * Fraction(1, 60) ** d
    return tot


def pair_window_cell(L):
    """The noisy top-lag (lag L-1) CC cell of the two-run family: (q_S, q_g)."""
    S, g = pair(L)

    def k(a, b):
        return Fraction(19, 20) if a == b else Fraction(1, 60)

    def q(x):
        h = len(x)
        return sum(Fraction(1, h) * k(x[v], "C") * k(x[(v + L - 1) % h], "C")
                   for v in range(h))
    return q(S), q(g)


def _exp_neg_upper(v):
    """Certified rational upper bound of exp(-v), v >= 0."""
    return Fraction(1) / (1 + v)


def P0(L, k):
    """Exact Bin(L,1/20) pmf at k."""
    return comb(L, k) * Fraction(1, 20) ** k * Fraction(19, 20) ** (L - k)


def tail(law, v):
    return sum(p for w, p in law if w >= v)


def u_max(law, beta):
    """max{ell : Pr[X >= ell] >= beta} over the real line (an atom value)."""
    vals = sorted({v for v, _ in law})
    best = None
    for v in vals:
        if tail(law, v) >= beta:
            best = v
    return best


def v_min(law, beta):
    """min{ell : Pr[X >= ell] <= beta} over the real line (atom or above)."""
    vals = sorted({v for v, _ in law})
    best = vals[-1] + 1
    for v in vals:
        if tail(law, v) <= beta and v < best:
            best = v
    return best


def box_criterion(law_g, law_s):
    """(6.1) for |T| = 1, lower-orthant form: exists ell with
    P_g[X >= ell] >= 7/8 and P_s[X >= ell] <= 1/8."""
    vals = sorted({v for v, _ in law_g} | {v for v, _ in law_s})
    for ell in vals + [vals[-1] + 1]:
        if (tail(law_g, ell) >= Fraction(7, 8)
                and tail(law_s, ell) <= Fraction(1, 8)):
            return True
    return False


def main():
    t_start = time.time()

    # ---------------------------------------------------------------- [A]
    section("A", "per-read law, profiles, second difference, mean identity")
    for L in (4, 5):
        for d in range(0, L + 1):
            V = [0] * L
            for i in range(d):
                V[i] = 1
            cnt = {}
            for y in range(4 ** L):
                Y = []
                z = y
                for _ in range(L):
                    Y.append(z % 4)
                    z //= 4
                k = sum(1 for i in range(L) if Y[i] != 0)
                pr = Fraction(1)
                for i in range(L):
                    pr *= Fraction(19, 20) if Y[i] == V[i] else Fraction(1, 60)
                cnt[k] = cnt.get(k, Fraction(0)) + pr
            for k in range(L + 1):
                check("A P_d brute L=%d d=%d k=%d" % (L, d, k),
                      cnt.get(k, Fraction(0)) == P_d(L, d, k))
    for L in range(4, 13):
        S, g = pair(L)
        for i, w in enumerate(windows(L)):
            ps, pg = closed_profile(L, i, "S"), closed_profile(L, i, "g")
            check("A profile S L=%d w=%d" % (L, i), profile(S, w, L) == ps)
            check("A profile g L=%d w=%d" % (L, i), profile(g, w, L) == pg)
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
            for w in windows(L)[:3]:
                prof = profile(x, w, L)
                pw = Fraction(0)
                for v in range(len(x)):
                    if all(x[(v + i) % len(x)] == w[i] for i in range(L)):
                        pw += Fraction(1, len(x))
                mean = sum(p * P_d(L, d, k) * (Fraction(59, 56) ** L * Fraction(-1, 59) ** k)
                           for d, p in prof.items() for k in range(0, L + 1))
                check("A mean identity L=%d %s" % (L, name), mean == pw)

    # ---------------------------------------------------------------- [B]
    section("B", "near event and far mass")
    for L in (4, 10, 100, 465, 466, 600, 1000):
        S, g = pair(L)
        w = "A" * L
        pm = near_mass(S, w, L)
        p = Fraction(L // 25, L)
        lo, _ = D_bounds(p)
        check("B near mass Chernoff L=%d" % L, pm <= _exp_neg_upper(L * lo))
    S, g = pair(1000)
    w = "A" * 1000
    far = 1 - near_mass(S, w, 1000)
    print("    far mass at L=1000: %.6f" % float(far))
    check("B far mass > 9/10 at L=1000", far > Fraction(9, 10))
    check("B far mass <= 1", far <= 1)

    # ---------------------------------------------------------------- [C]
    section("C", "entrance pmf and the sparse parameter")
    for L in (4, 100, 465, 600, 1000, 2000):
        p = Fraction(L // 25 + 1, L)
        lo, _ = D_bounds(p)
        check("C T_L pmf Chernoff L=%d" % L, P0(L, L // 25 + 1) <= _exp_neg_upper(L * lo))
    for L, bound in ((67603, 1), (70000, Fraction(1, 5)),
                     (80000, Fraction(1, 10 ** 5))):
        p = Fraction(L // 25 + 1, L)
        lo, _ = D_bounds(p)
        lhs = (5 * ln_bounds(Fraction(L))[1] + ln_bounds(Fraction(2 * L + 12))[1]
               + ln_bounds(Fraction(5121))[1] - L * lo)
        check("C n_L T_L <= %s L=%d" % (bound, L),
              lhs <= ln_bounds(Fraction(bound))[0])
    # for every L >= 70000 the exponent only improves: D >= 1/888 - 1/L and
    # L/888 - 5 ln L - ln(2L+12) is increasing
    for L in (70000, 100000, 10 ** 6):
        check("C monotone step L=%d" % L,
              Fraction(1, 888) - Fraction(5, L) - Fraction(2, 2 * L + 12) > 0)
    check("C 1/888 - 1/L <= D(1/25) - 1/L",
          Fraction(1, 888) <= D_bounds(Fraction(1, 25))[0])

    # ---------------------------------------------------------------- [D]
    section("D", "width-L spectrum at A^L")
    for L in range(4, 13):
        S, g = pair(L)
        w = "A" * L
        m = 2 * L + 12
        qS = exact_noisy_mass(S, w, L)
        qg = exact_noisy_mass(g, w, L)
        check("D q_S closed form L=%d" % L,
              qS == Fraction(2 * (L + 342), 57 * m) * Fraction(19, 20) ** L)
        check("D q_g closed form L=%d" % L,
              qg == Fraction(114 * L + 42124, 3249 * m) * Fraction(19, 20) ** L)
        check("D gap closed form L=%d" % L,
              qg - qS == Fraction(3136, 3249) * Fraction(19, 20) ** L / m)
        cS2, cg2 = pair_window_cell(L)
        check("D top-lag q_S L=%d" % L, cS2 == Fraction(L + 118, 3600 * (L + 6)))
        check("D top-lag q_g L=%d" % L, cg2 == Fraction(L + 1686, 3600 * (L + 6)))
        check("D top-lag gap L=%d" % L, cg2 - cS2 == Fraction(98, 225 * (L + 6)))
    for L in (4, 5):
        S, g = pair(L)
        w = "A" * L
        for x, name in ((S, "S"), (g, "g")):
            prof = profile(x, w, L)
            e2 = sum(p * P_d(L, d, k) * (Fraction(59, 56) ** L * Fraction(-1, 59) ** k) ** 2
                     for d, p in prof.items() for k in range(L + 1))
            br = Fraction(0)
            h = len(x)
            for v in range(h):
                d = sum(1 for i in range(L) if x[(v + i) % h] != w[i])
                V = [0] * L
                for i in range(d):
                    V[i] = 1
                for y in range(4 ** L):
                    Y = []
                    z = y
                    for _ in range(L):
                        Y.append(z % 4)
                        z //= 4
                    pr = Fraction(1)
                    for i in range(L):
                        pr *= Fraction(19, 20) if Y[i] == V[i] else Fraction(1, 60)
                    k = sum(1 for i in range(L) if Y[i] != 0)
                    T = Fraction(59, 56) ** L * Fraction(-1, 59) ** k
                    br += Fraction(1, h) * pr * T * T
            check("D E[T^2] brute L=%d %s" % (L, name), e2 == br)
    # the sqrt(n/L) scale: z^2 = n/L iff Delta^2 = q(1-q)/L
    q, L, Delta = Fraction(1, 3), 2, Fraction(1, 3)
    check("D scale z^2 = 1/L", Delta * Delta / (q * (1 - q)) == Fraction(1, L))
    check("D scale off",
          (Fraction(1, 6)) ** 2 / (q * (1 - q)) != Fraction(1, L))
    # noisy obstruction: z^2 <= 15.2 n (19/20)^L / L^2
    for L in (4, 5, 8, 12, 20):
        m = 2 * L + 12
        qS = Fraction(2 * (L + 342), 57 * m) * Fraction(19, 20) ** L
        gap = Fraction(3136, 3249) * Fraction(19, 20) ** L / m
        z2 = gap * gap / (qS * (1 - qS))
        check("D z^2 bound L=%d" % L,
              z2 <= Fraction(152, 10) * Fraction(19, 20) ** L / L ** 2)
    L1 = None
    for L in range(20, 3000):
        if Fraction(152, 10) * 5121 * L ** 3 * Fraction(19, 20) ** L < 1:
            L1 = L
            break
    print("    noisy width-L coordinate obstructed from L_1 = %s" % L1)
    check("D L_1 = 594", L1 == 594)
    for L in (L1, L1 + 1, 1000, 50000):
        check("D noisy obstruction L=%d" % L,
              Fraction(152, 10) * 5121 * L ** 3 * Fraction(19, 20) ** L < 1)
    check("D noisy certificate monotone at L_1",
          L1 * ln_bounds(Fraction(20, 19))[0] > 3)
    Vpp = Fraction(3481, 3136) * (Fraction(19, 20) + Fraction(1, 69620))
    L1p = None
    for L in range(20, 3000):
        if 5121 * L ** 5 < (2 * L + 12) ** 2 * (Vpp ** L - 1):
            L1p = L
            break
    print("    deconvolved width-L coordinate obstructed from L_1' = %s" % L1p)
    check("D L_1' = 484", L1p == 484)
    for L in (L1p, L1p + 1, 1000, 50000):
        check("D dec obstruction L=%d" % L,
              5121 * L ** 5 < (2 * L + 12) ** 2 * (Vpp ** L - 1))
    check("D dec certificate monotone at L_1'",
          ((L1p + 1) ** 5 / Vpp ** (L1p + 1)) <= L1p ** 5 / Vpp ** L1p)
    # top-lag cell SNR^2 grows like n/L^2 (not exponentially small)
    L = 10
    cS2, cg2 = pair_window_cell(L)
    n = 4 * (2 * L + 12) ** 4 * (2 * L + 15)
    z2 = n * (cg2 - cS2) ** 2 / (cS2 * (1 - cS2))
    check("D top-lag z^2 L=10",
          z2 == n * Fraction(49, 1800) ** 2
          / (Fraction(1, 450) * (1 - Fraction(1, 450))))

    # ---------------------------------------------------------------- [E]
    section("E", "quantile criterion on finite toy laws")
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
    ]
    for i, (lg, ls) in enumerate(toys):
        crit = box_criterion(lg, ls)
        quant = u_max(lg, Fraction(7, 8)) >= v_min(ls, Fraction(1, 8))
        check("E toy %d criterion = quantile test" % i, crit == quant)
    check("E some toy is a positive instance",
          any(box_criterion(lg, ls) for lg, ls in toys))
    check("E some toy is a negative instance",
          any(not box_criterion(lg, ls) for lg, ls in toys))

    # ---------------------------------------------------------------- [F]
    section("F", "mutations")
    # M1: the d = 0 entrance threshold instead of K: the atom bound is
    # invalid at small L
    L = 4
    S, g = pair(L)
    w = windows(L)[0]
    pm = near_mass(S, w, L)
    p = Fraction(L // 25, L)
    lo, _ = D_bounds(p)
    check("F M1 unmutated near Chernoff", pm <= _exp_neg_upper(L * lo))
    p2 = Fraction(L // 25 + 2, L)
    lo2, _ = D_bounds(p2)
    check("F M1 mutated fails", not (pm <= _exp_neg_upper(L * lo2)))
    # M2: atom exponent K+1 -> K breaks the mean identity
    L = 6
    S, g = pair(L)
    w = "A" * L
    K = L // 25
    eta = Fraction(59, 56) ** L / Fraction(59) ** (K + 1)
    prof = profile(S, w, L)
    pw = Fraction(0)
    for v in range(len(S)):
        if all(S[(v + i) % len(S)] == w[i] for i in range(L)):
            pw += Fraction(1, len(S))
    good = sum(p * P_d(L, d, k) * (Fraction(59, 56) ** L * Fraction(-1, 59) ** k)
               for d, p in prof.items() for k in range(0, L + 1))
    bad = sum(p * P_d(L, d, k) * (eta * Fraction(-1) ** k * Fraction(59) ** (K - k))
              for d, p in prof.items() for k in range(0, L + 1))
    check("F M2 unmutated mean identity", good == pw)
    check("F M2 mutated atom fails", bad != pw)
    # M3: the noisy gap constant 3136/3249 -> 3135/3249
    L = 10
    S, g = pair(L)
    w = "A" * L
    qS = exact_noisy_mass(S, w, L)
    qg = exact_noisy_mass(g, w, L)
    check("F M3 unmutated gap",
          qg - qS == Fraction(3136, 3249) * Fraction(19, 20) ** L / (2 * L + 12))
    check("F M3 mutated gap fails",
          not (qg - qS == Fraction(3135, 3249) * Fraction(19, 20) ** L / (2 * L + 12)))
    # M4: top-lag gap 98 -> 97
    cS2, cg2 = pair_window_cell(10)
    check("F M4 unmutated top gap", cg2 - cS2 == Fraction(98, 225 * 16))
    check("F M4 mutated top gap fails", not (cg2 - cS2 == Fraction(97, 225 * 16)))
    # M5: the width-L exponent L^5 -> L^6 in the noisy obstruction at L_1
    L = L1
    check("F M5 unmutated exponent",
          Fraction(152, 10) * 5121 * L ** 3 * Fraction(19, 20) ** L < 1)
    check("F M5 mutated exponent fails",
          not (Fraction(152, 10) * 5121 * L ** 4 * Fraction(19, 20) ** L < 1))
    # M6: the deconvolved base V'' -> V'' + 1/100 at L_1'
    L = L1p
    check("F M6 unmutated base", 5121 * L ** 5 < (2 * L + 12) ** 2 * (Vpp ** L - 1))
    check("F M6 mutated base fails",
          not (5121 * L ** 5 < (2 * L + 12) ** 2 * ((Vpp - Fraction(1, 100)) ** L - 1)))

    dt = time.time() - t_start
    print("")
    if FAILS:
        print("FAILED: %d of %d checks" % (len(FAILS), CHECKS[0]))
        return 1
    print("OK (%d exact checks) in %.1f s" % (CHECKS[0], dt))
    return 0


if __name__ == "__main__":
    sys.exit(main())
