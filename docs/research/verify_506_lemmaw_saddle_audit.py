#!/usr/bin/env python3
"""Independent audit verifier for `lemmaw-saddle-506.md` (#506, milestone 2, O7).

Written for the `o7saddleaudit` packet (2026-12-17).  Standard library
only; integers and ``Fraction``s only; no randomness; no floating point in
any decision (square roots are bracketed with ``isqrt`` at 40 decimal
digits).  It shares no code with ``verify_506_lemmaw_saddle.py`` or any
other 506 verifier: every quantity is recomputed from the definitions in
the note (exact read law by explicit polynomial convolution, exact window
profiles by scanning the circular truth, exact binomial sums).

Blocks
  [A] Lemma 1 coefficient ratios Q/P_0 and R/P_0, all k, L = 2..24;
  [B] Theorem S1 saddle evaluation against the direct rational sum,
      L = 2..30;
  [C] Lemma 2: central moments of Bin(L,1/20) (interpolated exactly from
      exact values and then checked outside the interpolation range) and
      the polynomial identity E[Q2(K)^2] = 722 L (L-1), plus K1;
  [D] Theorem S2 two-sided bounds, L = 2..50, and the derived estimates;
  [E] Theorem S3 constants: |Q2| bounds, the P_g/Q ratio bound, exact
      Hellinger brackets, the pushforward correction and the repaired
      upper constant;
  [F] Corollary S4 arithmetic: n_L, the 27 L chain, the exact constants;
  [G] repairs: the (6.1*) counterexample, the n-fold affinity chain, and
      exact small values of L^2 S(L) (the note's float line);
  [H] vector Hellinger at L = 4..5 dominates every coordinate value.

Prints the number of checks and OK on success.
"""

from fractions import Fraction as Fr
from math import comb, isqrt, ceil

SCALE = 10 ** 40
CHECK = 0


def check(cond, what):
    global CHECK
    CHECK += 1
    if not cond:
        raise AssertionError(what)


# --------------------------------------------------------------- exact laws
def pd_law(L, d):
    """P_d(k) = [z^k] (19+z)^(L-d) (1+59z)^d / (20^(L-d) 60^d), exact list."""
    poly = [1]
    for _ in range(L - d):
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] += 19 * c
            nxt[i + 1] += c
        poly = nxt
    for _ in range(d):
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] += c
            nxt[i + 1] += 59 * c
        poly = nxt
    den = 20 ** (L - d) * 60 ** d
    return [Fr(c, den) for c in poly]


def profile(x, w):
    """Distance profile of the circular truth x against the window w."""
    h, L = len(x), len(w)
    prof = [0] * (L + 1)
    for i in range(h):
        d = 0
        for j in range(L):
            if x[(i + j) % h] != w[j]:
                d += 1
        prof[d] += 1
    return prof


def mixture(x, w):
    """Law of k(Y,w) for a uniform read start on the circular truth x."""
    L, h = len(w), len(x)
    out = [Fr(0)] * (L + 1)
    for d, cnt in enumerate(profile(x, w)):
        if cnt:
            law = pd_law(L, d)
            for k in range(L + 1):
                out[k] += Fr(cnt, h) * law[k]
    return out


def binom_pmf(L, k):
    return Fr(comb(L, k)) * Fr(1, 20) ** k * Fr(19, 20) ** (L - k)


def q2(k, L):
    """The note's Q2, in expanded form 400k^2 - (40L+360)k + L(L-1)."""
    return 400 * k * k - (40 * L + 360) * k + L * (L - 1)


def two_run(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def s_direct(L):
    S, _ = two_run(L)
    Q = mixture(S, "A" * L)
    P0, P1, P2 = pd_law(L, 0), pd_law(L, 1), pd_law(L, 2)
    R = [P0[k] - 2 * P1[k] + P2[k] for k in range(L + 1)]
    return sum(R[k] * R[k] / Q[k] for k in range(L + 1))


def c_l(L):
    return Fr(57 * (L + 6)) * Fr(3136, 3249) ** 2 / Fr(L * L * (L - 1) ** 2)


def s_expectation(L):
    tot = Fr(0)
    for k in range(L + 1):
        tot += binom_pmf(L, k) * Fr(q2(k, L) ** 2, L + 1120 * k + 342)
    return tot


def s_saddle(L):
    return c_l(L) * s_expectation(L)


K1 = Fr(19668992, 513)


def s_low(L):
    return K1 * Fr(L + 6) / Fr(L * (L - 1) * (1121 * L + 342))


def s_high(L):
    return K1 * Fr(L + 6) / Fr(L * (L - 1) * (L + 342))


# -------------------------------------------------------- central moments
def moment_exact(L, j):
    return sum(binom_pmf(L, k) * Fr(20 * k - L, 20) ** j for k in range(L + 1))


def poly_mul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fr(0)) + (b[i] if i < len(b) else Fr(0))
            for i in range(n)]


def poly_scale(a, c):
    return [c * x for x in a]


def poly_norm(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def interpolate(points):
    """Lagrange interpolation through (x, y) pairs with distinct x."""
    result = [Fr(0)]
    for i, (xi, yi) in enumerate(points):
        term = [Fr(yi)]
        for j, (xj, _) in enumerate(points):
            if i == j:
                continue
            term = poly_mul(term, [-Fr(xj), Fr(1)])
            term = poly_scale(term, Fr(1, xi - xj))
        result = poly_add(result, term)
    return result


def poly_eval(p, x):
    acc = Fr(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


# ------------------------------------------------------------ Hellinger
def sqrt_bracket(r):
    """Exact bracket lo <= sqrt(r) < hi with lo, hi dyadic at SCALE."""
    s = isqrt(r.numerator * SCALE * SCALE // r.denominator)
    return Fr(s, SCALE), Fr(s + 1, SCALE)


def h2_bracket(P, Q):
    lo = Fr(0)
    hi = Fr(0)
    keys = set(P) | set(Q)
    for key in keys:
        p, q = P.get(key, Fr(0)), Q.get(key, Fr(0))
        if p == 0 and q == 0:
            continue
        a, b = sqrt_bracket(p)
        c, d = sqrt_bracket(q)
        lo += max(Fr(0), a - d, c - b) ** 2
        hi += max(b - c, d - a) ** 2
    return lo, hi


def as_dict(law):
    return {k: v for k, v in enumerate(law) if v}


def push_forward(law, k0):
    """Push k -> F: k <= k0 collapses to the atom 0, far k stay distinct."""
    out = {}
    near = Fr(0)
    for k, v in law.items():
        if k <= k0:
            near += v
        else:
            out[k] = v
    if near:
        out[0] = near
    return out


# ---------------------------------------------------------------- blocks
def block_a():
    for L in range(2, 25):
        S, _ = two_run(L)
        Q = mixture(S, "A" * L)
        P0 = pd_law(L, 0)
        P1, P2 = pd_law(L, 1), pd_law(L, 2)
        for k in range(L + 1):
            R = P0[k] - 2 * P1[k] + P2[k]
            check(Q[k] == Fr(L + 1120 * k + 342, 57 * (L + 6)) * P0[k],
                  f"[A] Q/P0 L={L} k={k}")
            check(R == Fr(3136, 3249) * Fr(q2(k, L), L * (L - 1)) * P0[k],
                  f"[A] R/P0 L={L} k={k}")


def block_b():
    for L in range(2, 31):
        check(s_saddle(L) == s_direct(L), f"[B] saddle L={L}")


def block_c():
    # exact central moments, interpolated as degree-<=4 polynomials from
    # five exact values, then checked on a much longer range
    polys = {}
    for j in range(1, 5):
        pts = [(L, moment_exact(L, j)) for L in range(2, 7)]
        polys[j] = interpolate(pts)
        for L in range(7, 61):
            check(poly_eval(polys[j], L) == moment_exact(L, j),
                  f"[C] moment W^{j} L={L}")
    # the moment polynomials are the standard binomial ones
    Lp = [Fr(0), Fr(1, 20)]
    one_minus = [Fr(19, 20)]
    check(poly_norm(polys[2]) == poly_norm(poly_mul(Lp, one_minus)), "[C] EW2 formula")
    check(poly_norm(polys[3]) == poly_norm(poly_mul(poly_mul(Lp, one_minus),
                              [Fr(18, 20)])), "[C] EW3 formula")
    var = poly_mul(Lp, one_minus)
    fourth = poly_add(var, poly_scale(poly_mul(var, [-Fr(2), Fr(1)]),
                                     Fr(57, 400)))
    check(poly_norm(polys[4]) == poly_norm(fourth), "[C] EW4 formula")
    # Q2^2 = 160000 W^4 - 288000 W^3 + (129600-15200L) W^2
    #        + 13680 L W + 361 L^2   as polynomials in L (coefficient of W)
    total = poly_add(poly_add(poly_scale(polys[4], Fr(160000)),
                              poly_scale(polys[3], Fr(-288000))),
                     poly_mul(polys[2], [Fr(129600), Fr(-15200)]))
    total = poly_add(total, [Fr(0), Fr(0), Fr(361)])
    check(poly_norm(total) == [Fr(0), Fr(-722), Fr(722)], "[C] E Q2^2 polynomial")
    for L in range(2, 61):
        check(sum(binom_pmf(L, k) * q2(k, L) ** 2 for k in range(L + 1))
              == 722 * L * (L - 1), f"[C] E Q2^2 exact L={L}")
    check(K1 == 57 * 722 * Fr(3136, 3249) ** 2, "[C] K1")


def block_d():
    for L in range(2, 51):
        s = s_saddle(L)
        check(s_low(L) <= s <= s_high(L), f"[D] two-sided L={L}")
    for L in (342, 343, 1000, 20000):
        check(s_low(L) >= K1 / Fr(1122 * L * L), f"[D] S >= K1/(1122L^2) L={L}")
    for L in (2, 3, 10, 100):
        check(s_high(L) <= 8 * K1 / Fr(L * L), f"[D] S <= 8K1/L^2 L={L}")


def block_e():
    for L in range(2, 101):
        check(max(q2(k, L) for k in range(L + 1)) == 361 * L * (L - 1),
              f"[E] max Q2 L={L}")
        check(min(q2(k, L) for k in range(L + 1)) >= -19 * L - 81,
              f"[E] min Q2 L={L}")
        check(-19 * L - 81 >= -361 * L * (L - 1), f"[E] |Q2| L={L}")
    for L in (20000, 30000, 40000, 100000):
        bound = Fr(3136, 3249) * 361 * 57 * (L + 6) / Fr((2 * L + 12) * (L + 342))
        check(bound <= Fr(1, 2), f"[E] ratio bound L={L}")
    check(Fr(3136, 3249) * 361 * 57 / 2 < 9931, "[E] ratio constant < 9931")
    check(9931 <= Fr(1, 2) * (19520 + 342), "[E] L threshold 19520")
    # repaired upper constant: u^2 S_high <= K1/(2 L^4)
    for L in range(2, 201):
        u = Fr(1, 2 * L + 12)
        check(u * u * s_high(L) <= K1 / Fr(2 * L ** 4), f"[E] upper const L={L}")
        check(2 * (L + 6) * (L - 1) * (L + 342) >= L ** 3,
              f"[E] upper const poly L={L}")
    # exact Hellinger brackets
    for L in range(4, 31):
        S, _ = two_run(L)
        Q = mixture(S, "A" * L)
        P0, P1, P2 = pd_law(L, 0), pd_law(L, 1), pd_law(L, 2)
        R = [P0[k] - 2 * P1[k] + P2[k] for k in range(L + 1)]
        u = Fr(1, 2 * L + 12)
        Pg = [Q[k] + u * R[k] for k in range(L + 1)]
        chi = sum((Pg[k] - Q[k]) ** 2 / Q[k] for k in range(L + 1))
        tv = sum(abs(Pg[k] - Q[k]) for k in range(L + 1)) / 2
        lo, hi = h2_bracket(as_dict(Pg), as_dict(Q))
        k0 = L // 25
        PF = push_forward(as_dict(Pg), k0)
        QF = push_forward(as_dict(Q), k0)
        loF, hiF = h2_bracket(PF, QF)
        a = sum(v for k, v in as_dict(Pg).items() if k <= k0)
        b = sum(v for k, v in as_dict(Q).items() if k <= k0)
        check(lo <= hi, f"[E] bracket order L={L}")
        check(hi <= chi, f"[E] H2 <= chi2 L={L}")
        check(tv * tv <= lo, f"[E] TV^2 <= H2 L={L}")
        check(5 * lo >= chi, f"[E] H2/chi2 >= 1/5 L={L}")
        check(loF <= hiF, f"[E] F bracket order L={L}")
        check(loF > 0, f"[E] F positive L={L}")
        check(loF >= hi - (a + b), f"[E] pushforward rigorous L={L}")
        if L >= 10:
            check(Fr(1) <= L ** 4 * lo and L ** 4 * hi <= 100,
                  f"[E] L^4 H2 range L={L}")


def n_l(C0, L):
    B = 2 * L + 12
    return ceil(4 * C0 * B ** 4 * (B + 3))


def block_f():
    for C0 in (Fr(1), Fr(1, 4), Fr(7)):
        for L in (10, 11, 20, 100, 1000, 10000, 20000):
            check(n_l(C0, L) >= 128 * C0 * L ** 5,
                  f"[F] n_L lower C0={C0} L={L}")
    for C0 in (Fr(1), Fr(10 ** 6), Fr(1, 4)):
        for L in (10, 20, 100, 1000, 20000):
            check(n_l(C0, L) <= 5121 * max(C0, 1) * L ** 5,
                  f"[F] n_L upper C0={C0} L={L}")
    check(128 * K1 / 179520 >= 27, "[F] 128 K1/179520 >= 27")
    L = 10 ** 5
    check(n_l(1, L) * K1 / Fr(179520 * L ** 4) >= 27 * L, "[F] n_L h^2 >= 27L")
    check(27 >= Fr(9, 16), "[F] 27L > 9/16")


def block_g():
    # (6.1*) counterexample: survival functions with sup Gap = 4/5 but no
    # (7/8, 1/8) witness
    g_law = {1: Fr(4, 5), 0: Fr(1, 5)}
    s_law = {1: Fr(1, 20), 0: Fr(19, 20)}

    def surv(law, t):
        return sum(v for k, v in law.items() if k >= t)

    levels = sorted(set(g_law) | set(s_law))
    cuts = [l - Fr(1, 2) for l in levels] + levels + [levels[-1] + Fr(1, 2)]
    gaps = [surv(g_law, t) - surv(s_law, t) for t in cuts]
    check(max(gaps) == Fr(3, 4), "[G] sup Gap = 3/4")
    check(max(gaps) >= Fr(3, 4), "[G] sup Gap >= 3/4")
    check(not any(surv(g_law, t) >= Fr(7, 8) and surv(s_law, t) <= Fr(1, 8)
                  for t in cuts), "[G] no (7/8,1/8) witness")
    # min(x,1) <= sqrt(x), the affinity chain
    for num in range(0, 40):
        for den in (1, 2, 3, 7, 19, 39, 40):
            x = Fr(num, den)
            check(min(x, Fr(1)) <= max(sqrt_bracket(x)[0], Fr(0)) + Fr(1, SCALE),
                  f"[G] min <= sqrt x={x}")
    # n-fold product: 1 - TV_n <= prod affinity (bracketed)
    a = Fr(1, 4)
    P1, Q1 = {0: Fr(1, 2), 1: Fr(1, 2)}, {0: Fr(1, 2) + a, 1: Fr(1, 2) - a}
    rho = sum(sqrt_bracket(P1[x] * Q1[x])[1] for x in P1)
    for n in (2, 3, 4):
        Pn, Qn = {}, {}
        for bits in range(2 ** n):
            pw, qw = Fr(1), Fr(1)
            for i in range(n):
                bit = (bits >> i) & 1
                pw *= P1[bit]
                qw *= Q1[bit]
            Pn[bits], Qn[bits] = pw, qw
        tv = sum(abs(Pn[x] - Qn[x]) for x in Pn) / 2
        check(1 - tv <= rho ** n, f"[G] affinity chain n={n}")
    # the m^4 family: both the n-fold Hellinger and the n-fold TV tend to 1
    for m in (3, 4):
        n = m ** 4
        a = Fr(1, m)
        Q1 = {0: Fr(1, 2) + a, 1: Fr(1, 2) - a}
        rho_hi = sum(sqrt_bracket(Fr(1, 2) * Q1[x])[1] for x in Q1)
        h_n_sq = 1 - (2 * rho_hi - 1) ** n
        keep = Fr(0)
        for j in range(n + 1):
            keep += Fr(comb(n, j)) * min(Fr(1, 2 ** n),
                                         Q1[0] ** j * Q1[1] ** (n - j))
        check(h_n_sq >= Fr(99, 100), f"[G] H_n large m={m}")
        check(1 - keep >= Fr(99, 100), f"[G] TV_n large m={m}")
    # exact small values of L^2 S(L) (the note's float evidence line)
    for L in (1000, 2000):
        val = L * L * s_saddle(L)
        check(val < 1000, f"[G] L^2 S(L) small L={L}")
    check(Fr(713, 1) < 1000 ** 2 * s_saddle(1000) < Fr(714), "[G] L^2 S(1000)")
    check(Fr(692, 1) < 2000 ** 2 * s_saddle(2000) < Fr(693), "[G] L^2 S(2000)")


def block_h():
    for L in (4, 5, 6):
        S, g = two_run(L)
        h = len(g)
        words = []
        for i in range(h):
            w = "".join(g[(i + j) % h] for j in range(L))
            if w not in words:
                words.append(w)
        k0 = L // 25

        def image(k):
            return 0 if k <= k0 else k

        laws = {}
        for x, tag in ((S, "S"), (g, "g")):
            law = {}
            for i in range(h):
                key = tuple(image(sum(1 for a, b in zip(
                    (x[(i + j) % len(x)] for j in range(L)), w) if a != b))
                    for w in words)
                law[key] = law.get(key, Fr(0)) + Fr(1, h)
            laws[tag] = law
        lo, hi = h2_bracket(laws["g"], laws["S"])
        for w in words:
            Q = mixture(S, w)
            Pg = mixture(g, w)
            k0 = L // 25
            PF = push_forward(as_dict(Pg), k0)
            QF = push_forward(as_dict(Q), k0)
            _, hi_marg = h2_bracket(PF, QF)
            check(lo >= hi_marg, f"[H] vector >= coordinate L={L} w={w}")
        check(lo <= hi, f"[H] vector bracket L={L}")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    block_h()
    print(f"OK ({CHECK} exact checks)")


if __name__ == "__main__":
    main()
