#!/usr/bin/env python3
"""Finite verifier for docs/research/pinning-autocorrelation-506.md (#506).

Checks exact identities and constant bounds for the letter-law pinning
analysis at the honest sample scale B^4 t / L.  Standard library only;
independent of the other session-49 verifiers.  Run from the repository
root:

    python3 docs/research/verify_506_pinning.py

Ends with OK.
"""

from fractions import Fraction
from itertools import product
import math

# Four-letter DNA alphabet; exact small-case words use letters 0 and 1.
ALPHABET = (0, 1, 2, 3)


def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


LAMBDA = Fraction(14, 15)


# ---------------------------------------------------------------- helpers
def circular_windows(S, L):
    h = len(S)
    return [tuple(S[(x + j) % h] for j in range(L)) for x in range(h)]


def window_dist(S, L):
    h = len(S)
    d = {}
    for w in circular_windows(S, L):
        d[w] = d.get(w, 0) + 1
    return {w: Fraction(c, h) for w, c in sorted(d.items())}


def composition(S, a):
    return Fraction(sum(1 for s in S if s == a), len(S))


def gamma(S, a, b, d):
    """Circular autocovariance of letter indicators at lag d."""
    h = len(S)
    pa, pb = composition(S, a), composition(S, b)
    return Fraction(
        sum(
            ((1 if S[x] == a else 0) - pa) * ((1 if S[(x + d) % h] == b else 0) - pb)
            for x in range(h)
        ),
        h,
    )


def clean_freq(S, a, x, L):
    h = len(S)
    return Fraction(sum(1 for j in range(L) if S[(x + j) % h] == a), L)


def clean_cov(S, a, b, L):
    h = len(S)
    ea, eb = composition(S, a), composition(S, b)
    return Fraction(
        sum(
            (clean_freq(S, a, x, L) - ea) * (clean_freq(S, b, x, L) - eb)
            for x in range(h)
        ),
        h,
    )


def noisy_conditional_cov(S, a, b, L):
    """E_x[Cov(f_a,f_b | start x)] for the four-letter 5% channel."""
    h = len(S)
    total = Fraction(0)
    for x in range(h):
        w = [S[(x + j) % h] for j in range(L)]
        dist = {}
        for y in product(ALPHABET, repeat=L):
            p = Fraction(1)
            for j in range(L):
                p *= K(y[j], w[j])
            dist[y] = p
        fa = sum(p * Fraction(sum(1 for yj in y if yj == a), L) for y, p in dist.items())
        fb = sum(p * Fraction(sum(1 for yj in y if yj == b), L) for y, p in dist.items())
        fab = sum(
            p
            * Fraction(sum(1 for yj in y if yj == a), L)
            * Fraction(sum(1 for yj in y if yj == b), L)
            for y, p in dist.items()
        )
        total += fab - fa * fb
    return total / h


def noisy_mean_cov(S, a, b, L):
    """Cov_x(E[f_a|x], E[f_b|x]) for the four-letter 5% channel."""
    h = len(S)
    means = []
    for x in range(h):
        w = [S[(x + j) % h] for j in range(L)]
        m = []
        for a_ in (a, b):
            val = Fraction(0)
            for y in product(ALPHABET, repeat=L):
                p = Fraction(1)
                for j in range(L):
                    p *= K(y[j], w[j])
                val += p * Fraction(sum(1 for yj in y if yj == a_), L)
            m.append(val)
        means.append(m)
    ma = sum(m[0] for m in means) / h
    mb = sum(m[1] for m in means) / h
    return Fraction(sum((m[0] - ma) * (m[1] - mb) for m in means), h)


def binary_words(h):
    return [tuple((n >> i) & 1 for i in range(h)) for n in range(2**h)]


# ---------------------------------------------------------------- checks
def check_covariance_identity():
    cases = 0
    for h in range(2, 9):
        for S in binary_words(h):
            for L in range(2, h + 1):
                for a in (0, 1):
                    lhs = clean_cov(S, a, a, L)
                    rhs = Fraction(
                        sum((L - abs(d)) * gamma(S, a, a, d) for d in range(-(L - 1), L)),
                        L * L,
                    )
                    assert lhs == rhs, (S, L, a, lhs, rhs)
                    cases += 1
    return f"covariance identity: {cases} exact (word, L, letter) cases"


def check_zero_sum():
    cases = 0
    for h in range(2, 8):
        for S in binary_words(h):
            for a in (0, 1):
                assert sum(gamma(S, a, a, d) for d in range(h)) == 0
                cases += 1
    return f"zero total autocorrelation: {cases} exact cases"


def check_noisy_decomposition():
    cases = 0
    for h in range(2, 6):
        for S in binary_words(h):
            pi = [composition(S, a) for a in ALPHABET]
            Kpi = [sum(K(a, s) * pi[s] for s in ALPHABET) for a in ALPHABET]
            Sigma = [
                [(Kpi[a] if a == b else 0) - Kpi[a] * Kpi[b] for b in ALPHABET]
                for a in ALPHABET
            ]
            for L in range(2, min(h, 3) + 1):
                for a in (0, 1):
                    got = noisy_conditional_cov(S, a, a, L) + noisy_mean_cov(S, a, a, L)
                    want = (
                        LAMBDA * LAMBDA * clean_cov(S, a, a, L)
                        + (Sigma[a][a] - LAMBDA * LAMBDA * gamma(S, a, a, 0)) / L
                    )
                    assert got == want, (S, L, a, got, want)
                    cases += 1
    return f"noisy covariance decomposition: {cases} exact cases"


def block_word(a, h):
    return tuple([0] * a + [1] * (h - a))


def block_window_formula(a, h, L):
    d = {}
    d[tuple([0] * L)] = Fraction(a - L + 1, h)
    d[tuple([1] * L)] = Fraction(h - a - L + 1, h)
    for j in range(1, L):
        d[tuple([0] * j + [1] * (L - j))] = Fraction(1, h)
        d[tuple([1] * j + [0] * (L - j))] = Fraction(1, h)
    return d


def check_block_windows():
    cases = 0
    for L in range(2, 6):
        for h in range(2 * L, 13):
            for a in range(L, h - L + 1):
                S = block_word(a, h)
                assert window_dist(S, L) == block_window_formula(a, h, L), (L, h, a)
                cases += 1
    return f"block window law: {cases} exact cases"


def check_block_variance():
    closed = []
    for L in range(2, 9):
        h = 10 * L
        S = block_word(h // 2, h)
        direct = clean_cov(S, 0, 0, L)
        formula = Fraction(1, 4) - Fraction(L * L - 1, 3 * L * h)
        assert direct == formula, (L, direct, formula)
        closed.append((L, direct))
    low = 0
    for L in range(2, 9):
        for h in range(4 * L, 12 * L + 1):
            S = block_word(h // 2, h)
            v = clean_cov(S, 0, 0, L)
            assert v >= Fraction(1, 6), (L, h, v)
            low += 1
    return (
        "block variance at a=h/2: V_A = 1/4 - (L^2-1)/(3Lh) exact for h=10L, "
        f"L=2..8 (values {[float(v) for _, v in closed]}); V_A >= 1/6 for "
        f"h >= 4L ({low} cases)"
    )


def check_slope_constants():
    alpha = Fraction(19, 20) ** 2
    beta = Fraction(1, 60) ** 2
    gamma_ = Fraction(19, 20) * Fraction(1, 60)
    c1 = alpha + beta - 2 * gamma_
    worst_h = 0.0
    worst_a = 0.0
    for L in range(2, 400):
        for t in range(3, 21):
            # h error: slope sum_d w_d I_d with sum |w_d| = 3/(2L-1)
            h_err = (3 / (2 * (2 * L - 1))) / math.sqrt(t) * math.sqrt(L) / float(c1)
            # a error: average of L-1 bounded indicators, spread 1/2
            a_err = 1.0 / (float(alpha - beta) * math.sqrt(t * L))
            worst_h = max(worst_h, h_err)
            worst_a = max(worst_a, a_err)
            assert h_err < 0.5, (L, t, h_err)
            assert a_err < 0.5, (L, t, a_err)
    return (
        f"block moment estimators: worst h error {worst_h:.4f} < 1/2, "
        f"worst a error {worst_a:.4f} < 1/2 over 2<=L<400, 3<=t<=20, all B"
    )


def z_unc(c, h, hp):
    """h * dist(h' c / h, Z^4) in l_inf (a lower bound for z_con)."""
    return max(abs(hp * ca - h * round(Fraction(hp * ca, h))) for ca in c)


def z_con(c, h, hp):
    """min over integer c' with sum h' of ||c' h - c h'||_inf."""
    exact = [Fraction(hp * ca, h) for ca in c]
    base = [round(e) for e in exact]
    need = hp - sum(base)
    best = None
    for shift in product(range(-3, 4), repeat=4):
        if sum(shift) != need:
            continue
        cp = [base[i] + shift[i] for i in range(4)]
        z = max(abs(cp[i] * h - c[i] * hp) for i in range(4))
        if best is None or z < best:
            best = z
    assert best is not None
    return best


def check_integer_step():
    cases = 0
    for h in range(2, 13):
        for c in product(range(h + 1), repeat=4):
            if sum(c) != h or not any(c):
                continue
            g = 0
            for v in c:
                g = math.gcd(g, v)
            d = h // g
            for L in range(2, h + 1):
                for B in range(h, h + 8):
                    for hp in range(L, B + 1):
                        # z_con < 1 implies z_unc < 1; the converse
                        # implication checked below is the one used.
                        z = z_unc(c, h, hp)
                        if z < 1:
                            assert hp % d == 0, (c, h, hp, d, z)
                        cases += 1
    small = 0
    for h in range(2, 9):
        for c in product(range(h + 1), repeat=4):
            if sum(c) != h or not any(c):
                continue
            g = 0
            for v in c:
                g = math.gcd(g, v)
            d = h // g
            for hp in range(2, 21):
                zc = z_con(c, h, hp)
                assert zc >= z_unc(c, h, hp)
                assert (zc == 0) == (hp % d == 0), (c, h, hp, d, zc)
                if zc < 1:
                    assert hp % d == 0
                small += 1
    h, c = 100, (33, 33, 17, 17)
    g = math.gcd(*c)
    d = h // g
    extra = [(hp, z_con(c, h, hp)) for hp in range(2, 201) if hp % d != 0]
    best = min(extra, key=lambda p: p[1])
    assert best[1] >= 1, best
    return (
        f"integer step: {cases} cases with K<1 all proportional (multiples of d), "
        f"{small} exact constrained cases; "
        f"h=100 c=(33,33,17,17) d={d}: best non-multiple h'={best[0]} at z={best[1]}"
    )


def check_letter_route_block():
    L = 10
    h = 10 * L
    B = h
    t = 3
    V = Fraction(1, 4) - Fraction(L * L - 1, 3 * L * h)
    n = Fraction(B**4 * t, L)
    err = float(LAMBDA) * math.sqrt(float(V) / float(n))
    target = 1.0 / (2 * B * B)
    assert err > target, (err, target)
    return (
        f"block letter route: L={L}, h={h}, V_A={float(V):.4f}, "
        f"error bound {err:.3e} vs 1/(2B^2)={target:.3e} at t={t} "
        f"(ratio {err / target:.1f})"
    )


def block_pair_law(a, h, d):
    """Clean pair probabilities (s0 at 0, s1 at d) for the block word."""
    return {
        (0, 0): Fraction(a - d, h),
        (1, 1): Fraction(h - a - d, h),
        (0, 1): Fraction(d, h),
        (1, 0): Fraction(d, h),
    }


def check_block_pair_formulas():
    cases = 0
    alpha = Fraction(19, 20) ** 2
    beta = Fraction(1, 60) ** 2
    gamma_ = Fraction(19, 20) * Fraction(1, 60)
    for L in range(2, 7):
        for h in range(2 * L, 4 * L + 1):
            for a in range(L, h - L + 1):
                S = block_word(a, h)
                for d in range(1, L):
                    clean = block_pair_law(a, h, d)
                    # exact observed pair law by summing over clean pairs
                    obs = {}
                    for (s0, s1), p in clean.items():
                        for y0 in ALPHABET:
                            for y1 in ALPHABET:
                                obs[(y0, y1)] = obs.get((y0, y1), Fraction(0)) + p * K(y0, s0) * K(y1, s1)
                    assert obs[(0, 1)] == gamma_ + d * (alpha + beta - 2 * gamma_) / h
                    assert obs[(0, 0)] == (
                        beta + (alpha - beta) * Fraction(a, h) + d * (2 * gamma_ - alpha - beta) / h
                    ), (L, h, a, d)
                    cases += 1
    return f"block pair laws at offset d: {cases} exact cases"


def check_block_estimator_constants(C=16):
    alpha = Fraction(19, 20) ** 2
    beta = Fraction(1, 60) ** 2
    gamma_ = Fraction(19, 20) * Fraction(1, 60)
    c1 = alpha + beta - 2 * gamma_
    worst_h = 0.0
    worst_a = 0.0
    for L in range(2, 2001):
        for t in (3, 4, 8, 20, 40):
            # Hoeffding: two pair indicators, union bound 2*2*exp(-2 n u^2)=2^-t
            for B in (L, max(L, 4), 10 * L, 1000 * L):
                n = C * B**4 * t / L
                u = math.sqrt((t + 2) * math.log(2) / (2 * n))
                D = float(c1) * (L - 1) / B
                assert u < D / 2, (L, t, B, u, D)
                h_err = B * u / (D - u)
                a_err = B * u / float(alpha - beta)
                worst_h = max(worst_h, h_err)
                worst_a = max(worst_a, a_err)
                assert h_err < 0.5, (L, t, B, h_err)
                assert a_err < 0.5, (L, t, B, a_err)
    return (
        f"block estimators with C={C}: worst h error {worst_h:.4f} < 1/2, "
        f"worst a error {worst_a:.4f} < 1/2 over 2<=L<=2000, t in (3,4,8,20,40), "
        "B in (L,4,10L,1000L)"
    )


def block_gamma(a, h, x, y, d):
    S = block_word(a, h)
    px = composition(S, x)
    py = composition(S, y)
    return Fraction(
        sum(((1 if S[i] == x else 0) - px) * ((1 if S[(i + d) % h] == y else 0) - py) for i in range(h)),
        h,
    )


def check_block_cramer_rao():
    """Exact scalar CR bound for estimators that see only per-read letter counts."""
    pi = [Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)]
    Kpi = [sum(K(a, s) * pi[s] for s in ALPHABET) for a in ALPHABET]
    M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in ALPHABET] for a in ALPHABET]
    ratios = []
    for L in range(2, 21):
        h = 10 * L
        a = h // 2
        covg = [[Fraction(0)] * 4 for _ in range(4)]
        for x in range(4):
            for y in range(4):
                covg[x][y] = Fraction(
                    sum((L - abs(d)) * block_gamma(a, h, x, y, d) for d in range(-(L - 1), L)),
                    L * L,
                )
        Sigma = [[(Kpi[x] if x == y else 0) - Kpi[x] * Kpi[y] for y in range(4)] for x in range(4)]
        g0 = [[block_gamma(a, h, x, y, 0) for y in range(4)] for x in range(4)]
        covf = [[LAMBDA * LAMBDA * covg[x][y] + (Sigma[x][y] - LAMBDA * LAMBDA * g0[x][y]) / L for y in range(4)] for x in range(4)]
        MC = [[sum(M[x][b] * covf[b][c] for b in range(4)) for c in range(4)] for x in range(4)]
        MM = [[sum(MC[x][c] * M[y][c] for c in range(4)) for y in range(4)] for x in range(4)]
        B = h
        for t in (3,):
            n = B**4 * t / L
            err = math.sqrt(float(MM[0][0]) / n)
            ratios.append((L, err * B * B))
    first = next(L for L, r in ratios if r > 0.5)
    assert first == 4, ratios
    assert all(r2 > r1 for (_, r1), (_, r2) in zip(ratios, ratios[1:]))
    return (
        "block CR floor (letter-based estimators): sqrt([M Cov(f) M^T]_AA/n) * B^2 = "
        + ", ".join(f"{r:.2f}" for _, r in ratios[:6])
        + f", ... at t=3; exceeds 1/2 from L={first} and grows like sqrt(L)"
    )


def main():
    checks = [
        check_covariance_identity,
        check_zero_sum,
        check_noisy_decomposition,
        check_block_windows,
        check_block_variance,
        check_slope_constants,
        check_integer_step,
        check_letter_route_block,
        check_block_pair_formulas,
        check_block_estimator_constants,
        check_block_cramer_rao,
    ]
    for fn in checks:
        print(fn())
    print("OK")


if __name__ == "__main__":
    main()
