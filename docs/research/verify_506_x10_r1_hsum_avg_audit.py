#!/usr/bin/env python3
"""Independent exact checker for the audit of x10-r1-hsum-avg-506.md.

Written from the definitions for the audit; shares no code with
verify_506_x10_r1_hsum_avg.py.  Standard library only, exact integers and
Fractions, no floating point in any decision, no randomness.

Sections:
[A] LOCAL-FAIL: cyclic window multisets of the explicit pair at L=12000 for
    R=9 and R=2000; all 512 expected observed-pattern counts at R=9; the
    same window equality exhaustively at reduced sizes; expected counts at a
    reduced size; an exact variance instance of LOCAL-FAIL (ii).
[B] RES-ID: the residue identity against the direct triple definition,
    exhaustively over all reads at L=12 and on patterned larger reads.
[C] RES-GAP: N_pair(+-x)=1, N_pair(0)=3, P(a)<=6, sum_Ax P = 10 on R1
    edge cases (a0 = 2x, a0 = c0, a0 = L-2x, ...); exact constants and the
    two-sided class-average gap.
[D] RES-VARLO: anchored-triple uniqueness (and the two genuinely bad lags);
    exact Var(Z_r - Z_r') at L=336 against c_* L/ell_min; the algebraic
    factor for every ell_min in [20,5000].
[E] RES-VARUP: exact Var at L=336,352 against 100 L/ell_min, and the exact
    Efron-Stein inequality Var <= (1/4) sum_i E[B_i^2].
[F] FOURIER: the fourth-moment identity of |Z|^2 at L=4 (Q(i)) and L=6
    (Q(omega_6)) over every truth, exactly; the rational chain 0.84.
[G] SPECTRUM: candidate count L-2-2B0 at L=12000.
[H] Constants: Delta, Gamma, 98/375, c_*, C_V, c_*/C_V, the family
    L = m 2^m (class sizes, FFT cost).
"""

from collections import Counter
from fractions import Fraction
import itertools
import sys

CHECKS = 0


def check(cond, label=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"check failed: {label}")


# ---------------------------------------------------------------- [A] LOCAL

def c_positions(L, x, a):
    return [0, x % L, (x + a) % L]


def window_offsets(L, x, a, R):
    """Multiset of length-R cyclic windows encoded by C-offset tuples."""
    pos = c_positions(L, x, a)
    cnt = Counter()
    for t in range(L):
        cnt[tuple(sorted((p - t) % L for p in pos if (p - t) % L < R))] += 1
    return cnt


def window_bits(L, x, a, R, t):
    S = set(c_positions(L, x, a))
    return tuple(1 if ((t + i) % L) in S else 0 for i in range(R))


def expected_counts(L, x, a, R):
    p1, p0 = Fraction(19, 20), Fraction(1, 60)
    true_counts = Counter(window_bits(L, x, a, R, t) for t in range(L))
    exp = [Fraction(0)] * (1 << R)
    for bits, mult in true_counts.items():
        for w in range(1 << R):
            prob = Fraction(1)
            for i in range(R):
                pr = p1 if bits[i] else p0
                ob = (w >> (R - 1 - i)) & 1
                prob *= pr if ob else (1 - pr)
            exp[w] += mult * prob
    return exp


def test_A():
    L, x = 12000, 1
    # the offset encoding agrees with the bit encoding at small R
    for R in (1, 2, 3, 5):
        for a in (10, 37):
            bits_counter = Counter(window_bits(L, x, a, R, t) for t in range(L))
            off_counter = Counter()
            for offs, mult in window_offsets(L, x, a, R).items():
                pat = tuple(1 if i in offs else 0 for i in range(R))
                off_counter[pat] += mult
            check(bits_counter == off_counter, "offset encoding")

    # explicit branch-scale pair (peak lags R=B0=2000, spectrum R=9)
    for R in (9, 2000):
        check(window_offsets(L, x, 4000, R) == window_offsets(L, x, 6000, R),
              f"explicit pair R={R}")

    # all 512 expected observed counts at R=9
    e1 = expected_counts(L, x, 4000, 9)
    e2 = expected_counts(L, x, 6000, 9)
    check(sum(e1) == L, "expected counts total")
    for w in range(1 << 9):
        check(e1[w] == e2[w], f"expected count {w}")

    # reduced sizes, exhaustively over all valid gaps
    for L2 in range(14, 61):
        for R in range(1, L2 // 7 + 1):
            gaps = list(range(R, L2 - R))
            if len(gaps) < 2:
                continue
            base = window_offsets(L2, 1, gaps[0], R)
            for a in gaps[1:]:
                check(window_offsets(L2, 1, a, R) == base,
                      f"reduced L={L2} R={R} a={a}")

    # reduced-size expected counts
    e1 = expected_counts(35, 1, 7, 5)
    e2 = expected_counts(35, 1, 12, 5)
    for w in range(1 << 5):
        check(e1[w] == e2[w], f"reduced expected {w}")

    # LOCAL-FAIL (ii): exact variance at L=14, R=2, f = indicator of (1,0)
    L2, R, x2, a2 = 14, 2, 1, 4
    p1, p0 = Fraction(19, 20), Fraction(1, 60)
    S = set(c_positions(L2, x2, a2))
    p = [p1 if t in S else p0 for t in range(L2)]
    target = (1, 0)
    e1f = Fraction(0)
    e2f = Fraction(0)
    for bits in itertools.product((0, 1), repeat=L2):
        prob = Fraction(1)
        for i, b in enumerate(bits):
            prob *= p[i] if b else (1 - p[i])
        cnt = sum(1 for t in range(L2)
                  if tuple(bits[(t + i) % L2] for i in range(R)) == target)
        val = Fraction(cnt, L2)
        e1f += prob * val
        e2f += prob * val * val
    var = e2f - e1f * e1f
    check(var <= Fraction(2 * R + 1, L2), "LOCAL-FAIL variance")


# ------------------------------------------------------------------ [B] RES-ID

def F_direct(u, x, a):
    L = len(u)
    return sum(u[t] * u[(t + x) % L] * u[(t + x + a) % L] for t in range(L))


def residue_direct(u, x, s):
    L = len(u)
    out = [0] * s
    for a in range(L):
        if a == 0 or a == (-x) % L:
            continue
        out[a % s] += F_direct(u, x, a)
    return out


def residue_via_counts(u, x, s):
    L = len(u)
    check(L % s == 0, "s divides L")
    U = [0] * s
    V = [0] * s
    for t in range(L):
        U[t % s] += u[t]
        V[t % s] += u[t] * u[(t + x) % L]
    main = [sum(V[c] * U[(c + x + r) % s] for c in range(s)) for r in range(s)]
    main[0] -= F_direct(u, x, 0)
    main[(-x) % s] -= F_direct(u, x, (-x) % L)
    return main


def test_B():
    L = 12
    for x in (1, 2, 3, 5):
        for s in (2, 3, 4, 6, 12):
            for bits in itertools.product((0, 1), repeat=L):
                u = list(bits)
                check(residue_direct(u, x, s) == residue_via_counts(u, x, s),
                      f"RES-ID L=12 x={x} s={s}")
    for L2 in (24, 36, 60, 120):
        for x in (1, 2, 5, 7):
            if x >= L2:
                continue
            for s in (2, 3, 4, 5, 6, 10, 12, 20, 30):
                if L2 % s or s >= L2:
                    continue
                for u in ([1 if t % 3 == 0 else 0 for t in range(L2)],
                          [1 if (t * t + t) % 5 in (0, 2) else 0 for t in range(L2)],
                          [1 if t in (0, 1, 5) else 0 for t in range(L2)],
                          [1] * L2):
                    check(residue_direct(u, x, s) == residue_via_counts(u, x, s),
                          f"RES-ID patterned L={L2} x={x} s={s}")


# ----------------------------------------------------------------- [C] RES-GAP

def npair(L, pos, d):
    S = set(pos)
    return sum(1 for p in pos if ((p + d) % L) in S)


def test_C():
    y0, d0 = Fraction(1, 60), Fraction(14, 15)
    Gamma = d0 ** 3 + 10 * y0 * d0 ** 2
    check(Gamma == Fraction(1078, 1125), "Gamma")
    check(d0 ** 3 / 2 - 10 * y0 * d0 ** 2 == Fraction(98, 375), "lower gap numerator")
    check(Fraction(98, 375) > 0, "lower gap positive")
    check(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135), "Delta")

    B0t = 20
    for L in range(30, 121):
        for x in (1, 2, 3, 5, L // 7):
            if x < 1 or x >= L:
                continue
            Ax = [a for a in range(L) if a != 0 and a != (-x) % L]
            for a0 in (2 * x, L - 2 * x, x + 1, L // 3, L // 2, L - x - 7, x + 9):
                c0 = L - x - a0
                if a0 <= B0t or c0 <= B0t or a0 >= L:
                    continue
                pos = [0, x % L, (x + a0) % L]
                check(len(set(pos)) == 3, "three C positions")
                check(npair(L, pos, x) == 1, "N_pair(x)=1")
                check(npair(L, pos, (-x) % L) == 1, "N_pair(-x)=1")
                check(npair(L, pos, 0) == 3, "N_pair(0)=3")
                total = 0
                for a in Ax:
                    P = npair(L, pos, a) + npair(L, pos, (x + a) % L)
                    check(P <= 6, "P<=6")
                    total += P
                check(total == 10, f"pairsum L={L} x={x} a0={a0}")

    # two-sided class-average gap, ell_min/ell_max >= 1/2
    for L in (120, 240, 336, 1024):
        for s in (2, 3, 4, 5, 8, 16):
            if L % s or L // s < 4:
                continue
            x, a0 = 1, L // 3
            pos = [0, x, (x + a0) % L]
            sizes = [len([a for a in range(L) if a != 0 and a != L - 1 and a % s == r])
                     for r in range(s)]
            ell_min, ell_max = min(sizes), max(sizes)
            if 2 * ell_min < ell_max:
                continue
            rstar = a0 % s

            def avgP(r):
                vals = [npair(L, pos, a) + npair(L, pos, (x + a) % L)
                        for a in range(L) if a != 0 and a != L - 1 and a % s == r]
                return Fraction(sum(vals), sizes[r])

            for r in range(s):
                if r == rstar:
                    continue
                diff = y0 * d0 ** 2 * (avgP(rstar) - avgP(r)) + d0 ** 3 / sizes[rstar]
                check(diff <= Gamma / ell_min, f"gap upper L={L} s={s} r={r}")
                check(diff >= Fraction(98, 375) / ell_min, f"gap lower L={L} s={s} r={r}")


# ------------- exact variance of low-degree polynomials in Bernoulli bits

def var_bernoulli(coeffs, p):
    """Exact Var of a polynomial in independent bits, via its chaos form.

    coeffs maps a sorted index tuple (repeats allowed) to a Fraction; the
    monomial is prod_i u_i (u_i^2 = u_i).  The chaos coefficient of a subset
    S is sum_{T superset S} c_T prod_{i in T\\S} p_i, and
    Var = sum_{S != empty} c_S^2 prod_{i in S} p_i(1-p_i).
    """
    cset = {}
    for key, c in coeffs.items():
        S = frozenset(key)
        cset[S] = cset.get(S, Fraction(0)) + c
    chaos = {}
    for T, cT in cset.items():
        Tl = sorted(T)
        subsets = [frozenset()]
        for i in Tl:
            subsets += [S | {i} for S in subsets]
        for S in subsets:
            coef = cT
            for i in T - S:
                coef *= p[i]
            chaos[S] = chaos.get(S, Fraction(0)) + coef
    total = Fraction(0)
    for S, cS in chaos.items():
        if not S:
            continue
        term = cS * cS
        for i in S:
            term *= p[i] * (1 - p[i])
        total += term
    return total


def mean_bernoulli(coeffs, p):
    total = Fraction(0)
    for key, c in coeffs.items():
        term = c
        for i in set(key):
            term *= p[i]
        total += term
    return total


def prod_prob(bits, p):
    prob = Fraction(1)
    for i, b in enumerate(bits):
        prob *= p[i] if b else (1 - p[i])
    return prob


def D_value(coeffs, bits):
    val = Fraction(0)
    for key, c in coeffs.items():
        term = c
        for i in key:
            term *= bits[i]
        val += term
    return val


def read_law(L, pos):
    S = set(pos)
    return [Fraction(19, 20) if t in S else Fraction(1, 60) for t in range(L)]


def D_coeffs(L, x, s, r, rp):
    """Coefficients of D = Z_r - Z_r' (residue classes of A_x)."""
    coeffs = {}
    for rr, sign in ((r, 1), (rp, -1)):
        R = [a for a in range(L) if a != 0 and a != (-x) % L and a % s == rr]
        for a in R:
            for t in range(L):
                key = tuple(sorted((t, (t + x) % L, (t + x + a) % L)))
                coeffs[key] = coeffs.get(key, Fraction(0)) + sign * Fraction(1, len(R))
    return coeffs


def test_D():
    # validate the exact variance engine against brute-force enumeration
    for L in (8, 12):
        for s in (2, 3, 4):
            if L % s:
                continue
            x, a0 = 1, L // 3
            p = read_law(L, c_positions(L, x, a0))
            rstar, r = a0 % s, (a0 % s + 1) % s
            coeffs = D_coeffs(L, x, s, r, rstar)
            mean = sum(prob * val for prob, val in
                       ((prod_prob(bits, p), D_value(coeffs, bits))
                        for bits in itertools.product((0, 1), repeat=L)))
            var_bf = sum(prob * (val - mean) ** 2 for prob, val in
                         ((prod_prob(bits, p), D_value(coeffs, bits))
                          for bits in itertools.product((0, 1), repeat=L)))
            check(var_bernoulli(coeffs, p) == var_bf, f"variance engine L={L} s={s}")

    # anchored-triple uniqueness, and the two genuinely bad lags
    for L in (64, 96):
        x = 1
        s = 16 if L == 64 else 24
        for a0 in (L // 3, L // 2, 2):
            pos = c_positions(L, x, a0)
            rstar = a0 % s
            r = (rstar + 1) % s
            for rr in (rstar, r):
                R = [a for a in range(L) if a != 0 and a != L - 1 and a % s == rr]
                seen = set()
                for a in R:
                    if a in (1, L - 2):
                        continue
                    for t in range(L):
                        tr = frozenset((t, (t + 1) % L, (t + 1 + a) % L))
                        check(tr not in seen, f"duplicate triple L={L} a={a}")
                        seen.add(tr)
            # a = 1 and a = L-2 have a second anchored representation in Z_L,
            # whose lag is x or -x, hence outside A_x: dropping them is
            # conservative (one of the two representations is not in D).
            for a, alt in ((1, L - 1), (L - 2, 1)):
                check(alt in (x, (-x) % L), f"alternative lag outside A_x, a={a}")

    # exact variance at an in-scope family instance: L=336, s=16, ell_min=20
    L, s, x = 336, 16, 1
    a0 = L // 3
    pos = c_positions(L, x, a0)
    p = read_law(L, pos)
    rstar = a0 % s
    r = (rstar + 1) % s
    sizes = [len([a for a in range(L) if a != 0 and a != L - 1 and a % s == q])
             for q in range(s)]
    ell_min = min(sizes)
    check(ell_min == 20, "ell_min = 20")
    coeffs = D_coeffs(L, x, s, r, rstar)
    var = var_bernoulli(coeffs, p)
    cstar = Fraction(59, 3600) ** 3 / 4
    check(var >= cstar * L / ell_min, "RES-VARLO at L=336")
    check(var <= 100 * L / ell_min, "RES-VARUP at L=336")

    # algebraic factor (|R|-2)/ell_R^2 sums, decreasing for e >= 4, so the
    # extremes e in {ell_min, 2 ell_min} are the worst case
    for ell_min in range(20, 5001):
        worst = Fraction(0)
        for e1 in (ell_min, 2 * ell_min):
            for e2 in (ell_min, 2 * ell_min):
                val = Fraction(e1 - 2, e1 * e1) + Fraction(e2 - 2, e2 * e2)
                if val < worst or worst == 0:
                    worst = val
        check(worst >= Fraction(1, 4 * ell_min), f"factor ell_min={ell_min}")


def test_E():
    # exact Efron-Stein inequality at a second in-scope instance
    L, s, x = 352, 16, 1
    a0 = L // 3
    pos = c_positions(L, x, a0)
    p = read_law(L, pos)
    rstar = a0 % s
    r = (rstar + 1) % s
    sizes = [len([a for a in range(L) if a != 0 and a != L - 1 and a % s == q])
             for q in range(s)]
    ell_min = min(sizes)
    check(ell_min == 21, "ell_min = 21")
    coeffs = D_coeffs(L, x, s, r, rstar)
    var = var_bernoulli(coeffs, p)
    check(var <= 100 * L / ell_min, "RES-VARUP at L=352")
    total = Fraction(0)
    for i in range(L):
        Bi = {}
        for key, c in coeffs.items():
            if i in key:
                rest = list(key)
                rest.remove(i)
                k2 = tuple(rest)
                Bi[k2] = Bi.get(k2, Fraction(0)) + c
        v = var_bernoulli(Bi, p)
        mu = mean_bernoulli(Bi, p)
        total += v + mu * mu
    check(total / 4 >= var, "Efron-Stein exact at L=352")


# ----------------------------------------------------------------- [F] FOURIER

def fourier_ring(L):
    if L == 4:
        def mul(z, w):
            return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])

        def add(z, w):
            return (z[0] + w[0], z[1] + w[1])

        def norm2(z):
            return z[0] * z[0] + z[1] * z[1]

        def omega_pow(k):
            return [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)),
                    (Fraction(-1), Fraction(0)), (Fraction(0), Fraction(-1))][k % 4]
    else:
        check(L == 6, "L in {4,6}")
        # omega^2 = omega - 1 ; norm(a + b omega) = a^2 + a b + b^2
        def mul(z, w):
            a, b = z
            c, d = w
            return (a * c - b * d, a * d + b * c + b * d)

        def add(z, w):
            return (z[0] + w[0], z[1] + w[1])

        def norm2(z):
            return z[0] * z[0] + z[0] * z[1] + z[1] * z[1]

        def omega_pow(k):
            out = (Fraction(1), Fraction(0))
            base = (Fraction(0), Fraction(1))
            for _ in range(k % 6):
                out = mul(out, base)
            return out
    return mul, add, norm2, omega_pow


def test_F():
    for L in (4, 6):
        mul, add, norm2, omega_pow = fourier_ring(L)
        p1, p0 = Fraction(19, 20), Fraction(1, 60)
        for truth in itertools.product((0, 1), repeat=L):
            p = [p1 if b else p0 for b in truth]
            sig2 = [q * (1 - q) for q in p]
            S2 = sum(sig2)
            S22 = (Fraction(0), Fraction(0))
            for t in range(L):
                w = omega_pow(2 * t)
                S22 = add(S22, (sig2[t] * w[0], sig2[t] * w[1]))
            rhs = 2 * S2 * S2 + norm2(S22) - 3 * sum(q * q for q in sig2) \
                + sum((1 - q) * q ** 4 + q * (1 - q) ** 4 for q in p)
            e2 = Fraction(0)
            e4 = Fraction(0)
            for u in itertools.product((0, 1), repeat=L):
                prob = Fraction(1)
                Z = (Fraction(0), Fraction(0))
                for t in range(L):
                    prob *= p[t] if u[t] else (1 - p[t])
                    eps = Fraction(u[t]) - p[t]
                    w = omega_pow(t)
                    Z = add(Z, (eps * w[0], eps * w[1]))
                a2 = norm2(Z)
                e2 += prob * a2
                e4 += prob * a2 * a2
            check(e2 == S2, "E|Z|^2 = S2")
            check(e4 == rhs, "fourth moment formula")

    # rational chain behind Var(Y) >= 0.84 S2^2
    check(3 * Fraction(19, 400) + 12 == Fraction(4857, 400), "variance constant")
    check(Fraction(4857, 400) <= 13, "13 bounds the constant")
    S2_min = Fraction(59 * 5000, 3600)
    check(S2_min == Fraction(1475, 18), "S2 minimum")
    check(13 / S2_min == Fraction(234, 1475), "13/S2")
    check(Fraction(234, 1475) <= Fraction(4, 25), "13/S2 <= 4/25")
    check(1 - Fraction(4, 25) == Fraction(21, 25), "0.84 factor")


# ---------------------------------------------------------------- [G] SPECTRUM

def test_G():
    L, B0 = 12000, 2000
    cnt = len([a for a in range(L) if B0 < a < L - 1 - B0])
    check(cnt == L - 2 - 2 * B0, "candidate count")
    check(cnt != L - 2 * B0 - 1, "the repaired display differs from L-2B0-1")


# ---------------------------------------------------------------- [H] CONSTANTS

def test_H():
    for m in range(10, 61):
        s = 1 << m
        L = m * s
        ell_min, ell_max = m - 1, m
        check(2 * ell_min >= ell_max, "class ratio")
        Q = 2 * s
        check(Q * (m + 1) <= 3 * L, "one-transform FFT cost")
        check(s * m == L, "s*log2(s) = L")
    cstar = Fraction(59, 3600) ** 3 / 4
    check(cstar > 0, "c_* positive")
    check(Fraction(cstar, 100) > 0, "c_*/C_V positive")


def main():
    for fn in (test_A, test_B, test_C, test_D, test_E, test_F, test_G, test_H):
        fn()
    print(f"verify_506_x10_r1_hsum_avg_audit: {CHECKS} exact checks, all pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
