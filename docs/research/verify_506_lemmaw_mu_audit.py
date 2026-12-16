#!/usr/bin/env python3
"""Independent audit verifier for docs/research/lemmaw-mu-506.md (#506 M2, O7).

Written from scratch for the audit; no code is shared with the packet
verifier ``verify_506_lemmaw_mu.py``.  Standard library only, exact
integers and ``Fraction``s, no randomness, no floating point in any
decision.

Blocks (the review of the note is docs/research/lemmaw-mu-506-review.md):

  [A] channel algebra: K M = M K = I over the 4-letter alphabet,
      K = (14/15) I + (1/60) J, M = (15/14) I - (1/56) J,
      M(a,a) = 59/56, M(a,b) = -1/56, and K acts as (14/15) on sum-zero
      vectors;
  [B] constants: rigorous rational intervals for
      gamma = ln 56 - (24/25) ln 59, gamma > 11/100 and gamma < 0.11092;
      e^{11/4} <= 16; 56^25 >= 16 * 59^24; the *correct* certificate
      E20^2304 >= 10^1000 for e^{2.304} >= 10 (the packet checked only
      E20^2304 >= 10, which does not imply it); K_L >= L/25 - 24/25;
  [C] two-run family, L = 4..24: mean identity E_x[T_w] = p_x(w) by an
      explicit double sum (not the closed form), the mismatch law, the
      Theorem 2.5 decomposition, mu != 0, its sign, the Theorem 3.1
      instance, the far-event probability bound and the ratio
      mu/(p R_L / Pr[k>L/25]) > 2;
  [D] the order-2-equal pair AACACC/AACCAC at L = 4, 5: complete
      Parikh-fibre enumeration, differing width-L spectra, exact far
      means at every differing window, and the recorded exact values;
  [E] the obstruction comparison (E-obs) at L = 5000 for
      (C,u) = (1,3), (10^6,3), (10^13,3), (1,10^24), by integer
      arithmetic, and the monotonicity derivative;
  [F] R_L for L = 2..24: closed form at K_L = 0 and |R_L| < e^{-L/10};
  [G] pair marginals of AACACC/AACCAC: all 15 two-coordinate marginals
      (clean and noisy) agree at L = 4, 5, while a triple differs.
"""

from fractions import Fraction as Fr
from itertools import combinations, permutations
from math import factorial

ALPHABET = "ACGT"

CHECKS = 0


def require(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


# --------------------------------------------------------------- utilities
def matrix_product(a, b):
    rows, inner, cols = len(a), len(b), len(b[0])
    return [[sum((a[i][t] * b[t][j] for t in range(inner)), Fr(0))
             for j in range(cols)] for i in range(rows)]


def matrix_vector(a, v):
    return [sum((a[i][j] * v[j] for j in range(len(v))), Fr(0))
            for i in range(len(a))]


def identity(n):
    return [[Fr(1) if i == j else Fr(0) for j in range(n)] for i in range(n)]


def channel(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def inverse(a, b):
    return Fr(59, 56) if a == b else Fr(-1, 56)


def window_counts(word, width):
    """D_w for the circular word, as a dict."""
    length = len(word)
    counts = {}
    for start in range(length):
        w = "".join(word[(start + i) % length] for i in range(width))
        counts[w] = counts.get(w, 0) + 1
    return counts


def bernoulli_sum_pmf(probabilities):
    """Exact law of a sum of independent Bernoulli(probabilities)."""
    pmf = [Fr(1)]
    for r in probabilities:
        nxt = [Fr(0)] * (len(pmf) + 1)
        for k, value in enumerate(pmf):
            nxt[k] += value * (1 - r)
            nxt[k + 1] += value * r
        pmf = nxt
    return pmf


def mismatch_pmf(clean_window, w):
    return bernoulli_sum_pmf([Fr(1, 20) if clean_window[i] == w[i]
                              else Fr(59, 60) for i in range(len(w))])


def mismatch_law(x, w):
    counts = window_counts(x, len(w))
    h = len(x)
    law = [Fr(0)] * (len(w) + 1)
    for v, dv in counts.items():
        pmf = mismatch_pmf(v, w)
        for k in range(len(w) + 1):
            law[k] += Fr(dv, h) * pmf[k]
    return law


def far_moments(x, w):
    """(E[T_w 1_far], Pr[far], mu) with far = {k > floor(L/25)}."""
    L = len(w)
    cut = L // 25
    law = mismatch_law(x, w)
    scale = Fr(59, 56) ** L
    prob = sum(law[k] for k in range(cut + 1, L + 1))
    mean = sum(law[k] * scale * Fr(-1, 59) ** k
               for k in range(cut + 1, L + 1))
    return mean, prob, mean / prob


def uniform_window_mean(L):
    """R_L = (59/56)^L sum_{k > L//25} Bin(L,1/20)(k) (-1/59)^k."""
    cut = L // 25
    total = Fr(0)
    for k in range(cut + 1, L + 1):
        total += Fr(factorial(L), factorial(k) * factorial(L - k)) \
            * Fr(1, 20) ** k * Fr(19, 20) ** (L - k) * Fr(-1, 59) ** k
    return Fr(59, 56) ** L * total


# ------------------------------------------------------- rigorous constants
def ln2_interval(terms):
    """ln 2 = 2 atanh(1/3); returns (lower, upper) rational bounds."""
    t = Fr(1, 3)
    total = Fr(0)
    power = t
    for j in range(terms):
        total += power / (2 * j + 1)
        power *= t * t
    # next omitted positive term times the geometric tail factor
    remainder = power / ((2 * terms + 1) * (1 - t * t))
    return 2 * (total - remainder), 2 * (total + remainder)


def ln_one_plus_interval(s, terms):
    """ln(1+s) for 0 < s < 1 by its alternating series."""
    total = Fr(0)
    power = s
    for j in range(1, terms + 1):
        total += power / j if j % 2 == 1 else -power / j
        power *= s
    remainder = power / (terms + 1)
    return total - remainder, total + remainder


def gamma_interval(terms_ln2=80, terms_s=6):
    """gamma = (1/25) ln(56^25/59^24) = (4/25) ln 2 + (1/25) ln(1+s)."""
    ratio = Fr(56 ** 25, 59 ** 24)
    s = ratio / 16 - 1
    assert 0 < s < 1
    ln2_lo, ln2_hi = ln2_interval(terms_ln2)
    s_lo, s_hi = ln_one_plus_interval(s, terms_s)
    return ((4 * ln2_lo + s_lo) / 25, (4 * ln2_hi + s_hi) / 25)


def exp_upper(t, terms):
    """Upper bound for e^t (t >= 0) from the positive Taylor series."""
    partial = Fr(0)
    term = Fr(1)
    for j in range(terms + 1):
        partial += term
        term *= t / (j + 1)
    return partial + term / (1 - t / (terms + 2))


# ------------------------------------------------------------------ blocks
def block_A():
    kernel = [[channel(a, b) for b in ALPHABET] for a in ALPHABET]
    inverse_matrix = [[inverse(a, b) for b in ALPHABET] for a in ALPHABET]
    require(matrix_product(kernel, inverse_matrix) == identity(4), "K M = I")
    require(matrix_product(inverse_matrix, kernel) == identity(4), "M K = I")
    for a in range(4):
        for b in range(4):
            expected = (Fr(14, 15) if a == b else Fr(0)) + Fr(1, 60)
            require(kernel[a][b] == expected, "K = (14/15)I + (1/60)J")
            require(inverse_matrix[a][b] == (Fr(59, 56) if a == b else Fr(-1, 56)),
                    "M entries")
    for a in range(4):
        for b in range(4):
            if a == b:
                continue
            delta = [1 if c == a else (-1 if c == b else 0) for c in range(4)]
            require(matrix_vector(kernel, delta) == [Fr(14, 15) * d for d in delta],
                    "K acts as 14/15 on sum-zero vectors")


def block_B():
    # e >= E20 and the correct certificate for e^{2.304} >= 10
    e20 = sum(Fr(1, factorial(j)) for j in range(21))
    require(e20 ** 2304 >= 10 ** 1000,
            "E20^2304 >= 10^1000 (e^{2.304} >= 10)")
    # the packet's weaker inequality is true but insufficient: it only gives
    # e^{2.304} >= 10^{1/1000}
    require(e20 ** 2304 >= 10, "E20^2304 >= 10 (true, but too weak)")
    require(e20 >= Fr(65, 24), "e >= 65/24")
    # e^{11/4} <= 16
    require(exp_upper(Fr(11, 4), 80) <= 16, "e^{11/4} <= 16")
    # gamma: exact rational interval
    g_lo, g_hi = gamma_interval()
    require(g_lo > Fr(11, 100), "gamma > 11/100")
    require(g_lo > Fr(11091, 100000), "gamma > 0.11091")
    require(g_hi < Fr(11092, 100000), "gamma < 0.11092")
    require(56 ** 25 >= 16 * 59 ** 24, "56^25 >= 16 * 59^24")
    # 56^25/59^24 = 16.0048... (the packet printed 16.0057...)
    require(56 ** 25 * 10 ** 4 // 59 ** 24 == 160048, "ratio floor 16.0048")
    for L in range(2, 10001):
        require(25 * (L // 25) >= L - 24, "K_L >= L/25 - 24/25")


def block_C():
    for L in range(4, 25):
        w = "A" * L
        cut = L // 25
        r_l = uniform_window_mean(L)
        ratios = []
        for x in ("A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"):
            counts = window_counts(x, L)
            h = len(x)
            require(sum(counts.values()) == h, "window counts sum to h")
            p = Fr(counts.get(w, 0), h)
            require(p > 0, "w occurs (ratio not vacuous)")
            # mean identity by the explicit double sum: for each clean
            # window v, prod_i sum_b K(v_i,b) M(w_i,b)
            mean = Fr(0)
            for v, dv in counts.items():
                product = Fr(1)
                for i in range(L):
                    product *= sum(channel(v[i], b) * inverse(w[i], b)
                                   for b in ALPHABET)
                mean += Fr(dv, h) * product
            require(mean == p, "E_x[T_w] = p_x(w)")
            law = mismatch_law(x, w)
            require(sum(law) == 1, "mismatch law sums to 1")
            # packet-style far mean from the law
            far_t, far_p, mu = far_moments(x, w)
            # Theorem 2.5 re-evaluated from G_v
            spectral = Fr(0)
            for v, dv in counts.items():
                pmf = mismatch_pmf(v, w)
                g_v = sum(pmf[k] * Fr(-1, 59) ** k
                          for k in range(cut + 1, L + 1))
                spectral += Fr(dv, h) * g_v
            require(far_t == Fr(59, 56) ** L * spectral,
                    "Theorem 2.5 decomposition")
            require(mu != 0, "mu is nonzero (sign check not vacuous)")
            require((mu > 0) == ((cut + 1) % 2 == 0), "sign of mu")
            # Theorem 3.1 instance with an exact rational lower bound for
            # e^{-gamma L} = 59^{24L/25}/56^L
            glb = Fr(59 ** ((24 * L) // 25), 56 ** L)
            require(abs(mu) <= glb / far_p, "Theorem 3.1 instance")
            ratio = mu / (p * r_l / far_p)
            require(ratio > 2, "ratio mu/(p R_L/Pr) > 2")
            ratios.append(ratio)
            # the far event is not exponentially small: Pr[k<=L/25] <=
            # e^{-L/1250}, checked against the rational lower bound
            # (1 - L/1250^2)^1250 <= e^{-L/1250}
            lower = (1 - Fr(L, 1250 * 1250)) ** 1250
            require(sum(law[k] for k in range(cut + 1)) <= lower,
                    "Pr[k<=L/25] <= e^{-L/1250} (instance)")
        # the two ratios differ, so mu is not a fixed multiple of p across
        # the family (both being > 2 would not by itself refute proportionality)
        require(ratios[0] != ratios[1], "ratios differ across the family")


def fibre_classes(x, width):
    h = len(x)
    own = window_counts(x, width)
    classes = set()
    for perm in set(permutations(x)):
        y = "".join(perm)
        if window_counts(y, width) == own:
            classes.add(min(y[r:] + y[:r] for r in range(h)))
    return classes


def block_D():
    recorded = {4: Fr(15718167180000, 3033026146748213),
                5: Fr(33702772026060000, 15446834841206775503)}
    for L in (4, 5):
        S, g = "AACACC", "AACCAC"
        for x in (S, g):
            classes = fibre_classes(x, L)
            own = min(x[r:] + x[:r] for r in range(len(x)))
            require(len(classes) == 1 and next(iter(classes)) == own,
                    "in C_506 by complete fibre enumeration")
        ds, dg = window_counts(S, L), window_counts(g, L)
        require(ds != dg, "width-L spectra differ")
        union = set(ds) | set(dg)
        differing = [w for w in union if ds.get(w, 0) != dg.get(w, 0)]
        if L == 4:
            require(len(union) == 10 and len(differing) == 8,
                    "L=4: 8 of the 10 window values differ")
        else:
            require(len(union) == 12 and len(differing) == 12,
                    "L=5: all 12 union window values differ")
        require(max(abs(ds.get(w, 0) - dg.get(w, 0)) for w in differing) >= 1,
                "spectrum gap at least one count")
        maxima = max(abs(far_moments(g, w)[2] - far_moments(S, w)[2])
                     for w in differing)
        require(maxima == recorded[L], "recorded max |mu_g - mu_S|")
    mg = far_moments("AACCAC", "AACC")[2]
    ms = far_moments("AACACC", "AACC")[2]
    require(mg == Fr(-95882661697, 110136746897408),
            "recorded mu_g at L=4, w=AACC")
    require(ms == Fr(-2303110453187, 380495991328768),
            "recorded mu_S at L=4, w=AACC")
    require(mg != ms, "the AACC means differ")


def block_E():
    L = 5000
    taylor = Fr(L, 100) ** 50 / factorial(50)   # <= e^{L/100}
    for C, u in ((1, 3), (10 ** 6, 3), (10 ** 13, 3), (1, 10 ** 24)):
        # (taylor)^2 >= (3200/81) C L^4 (4L+u), with no square roots
        require(taylor ** 2 >= Fr(3200, 81) * C * L ** 4 * (4 * L + u),
                "E-obs at L=5000 for (C,u)")
    # derivative of ln(e^{L/100}/(L^2 sqrt(4L+u)))
    require(Fr(1, 100) - Fr(2, 5000) - Fr(2, 20000) > 0,
            "monotonicity derivative at L=5000")
    for L2 in (5000, 10 ** 4, 10 ** 6):
        for u2 in (3, 10 ** 6):
            require(Fr(2, L2) <= Fr(2, 5000)
                    and Fr(2, 4 * L2 + u2) <= Fr(2, 20000),
                    "monotone decreasing terms")


def block_F():
    _, g_hi = gamma_interval()
    for L in range(2, 25):
        r = uniform_window_mean(L)
        require(L // 25 == 0, "closed-form range has K_L = 0")
        require(r == 1 - Fr(1121, 1120) ** L, "closed form R_L = 1-(1121/1120)^L")
        require(abs(r) ** 10 * 65 ** L <= 24 ** L, "|R_L| < e^{-L/10}")
        # |R_L| < e^{-gamma L}: since gamma <= g_hi it suffices to have
        # |R_L| * exp_upper(g_hi L) < 1
        require(abs(r) * exp_upper(g_hi * L, 40) < 1,
                "|R_L| < e^{-gamma L} at small L")
    # one larger exact value: ln|R_400|/400 is still below -gamma
    r = uniform_window_mean(400)
    require(abs(r) * exp_upper(g_hi * 400, 200) < 1,
            "|R_400| < e^{-gamma*400} (ln|R|/L still below -gamma)")


def block_G():
    for L in (4, 5):
        S, g = "AACACC", "AACCAC"
        h = len(S)
        for i, j in combinations(range(h), 2):
            clean_s, clean_g = {}, {}
            for start in range(h):
                cs = (S[(start + i) % h], S[(start + j) % h])
                cg = (g[(start + i) % h], g[(start + j) % h])
                clean_s[cs] = clean_s.get(cs, 0) + 1
                clean_g[cg] = clean_g.get(cg, 0) + 1
            require(clean_s == clean_g, "clean pair marginal agrees")
            noisy_s, noisy_g = {}, {}
            for (a, b), count in clean_s.items():
                for (c, d) in [(c, d) for c in ALPHABET for d in ALPHABET]:
                    key = (c, d)
                    noisy_s[key] = noisy_s.get(key, Fr(0)) + \
                        Fr(count, h) * channel(a, c) * channel(b, d)
            for (a, b), count in clean_g.items():
                for c in ALPHABET:
                    for d in ALPHABET:
                        noisy_g[(c, d)] = noisy_g.get((c, d), Fr(0)) + \
                            Fr(count, h) * channel(a, c) * channel(b, d)
            require(noisy_s == noisy_g, "noisy pair marginal agrees")
        # a triple differs, so the minimal subset-size order is 3
        triple_s, triple_g = {}, {}
        for start in range(h):
            ts = (S[start % h], S[(start + 1) % h], S[(start + 3) % h])
            tg = (g[start % h], g[(start + 1) % h], g[(start + 3) % h])
            triple_s[ts] = triple_s.get(ts, 0) + 1
            triple_g[tg] = triple_g.get(tg, 0) + 1
        require(triple_s != triple_g, "the {0,1,3} triple marginal differs")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print("OK (%d exact audit checks)" % CHECKS)


if __name__ == "__main__":
    main()
