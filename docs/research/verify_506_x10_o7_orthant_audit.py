#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-orthant-506.md (#506 milestone 2, O7, E27).

Written for the audit packet `o7orthantaudit-20261221`; no code is shared with
verify_506_x10_o7_orthant.py or with any other 506 verifier.  Standard library
only; integers and fractions.Fraction only; no randomness; no floating point
in any decision; no substring tests.

What it checks, with its own code and its own methods:

  [A] the setting: the pair, K_L, h, m, n_L, the exact eta_L bracket, the
      inert upper side, the window probabilities p_g, and the Hamming
      distance profiles of the eight window types - the profile formula is
      checked against a brute-force window enumeration at L = 2..40 and
      recomputed at L = 20000 by an independent overlap count;
  [B] P_d(k) by the direct convolution against the coefficient recurrence at
      L = 2..12 for d <= 3 and every k, and the normalisation of P_d;
  [C] the per-read moments G_d, G2_d by a descending exact Horner
      accumulation in base 59 (G) and 59^2 (G2) of the tail k > K_L, with
      the full sums cross-checked against the closed values 1120^L
      (d = 0, 0 otherwise) and 59^L 1120^{L-d}, the coefficient sum against
      20^{L-d} 60^d, and the base-59 tail recomputed by a second, different
      decomposition (the partial-binomial form) at d = 0, 1;
  [D] the window moments mu_x(w), sd_x(w) for the eight types at L = 20000
      and the note's brackets for them, plus D_A, D_M signs and brackets;
  [E] E[phi], Var[phi] at A^L under S with the exact minimum phi over the
      five shifts (truncated terms counted as zeros), by the same
      independent descending accumulation, and the note's brackets;
  [F] the certified upper quantiles c = max_w (phi_g(w) - (11/10) sd_g/sqrt n)
      with an exact proof that c >= u_g(w,7/8) for every w: reverse
      Berry-Esseen needs -z <= (11/10)(isqrt(n)+1)/isqrt(n), checked against
      a rational Phi upper bound plus the exact error bound;
  [G] Theorem 2: the exact minimum of h(x) = (a+x)/(b+s sqrt x) compared with
      10^4/sqrt(n), including the monotonicity input w_lo >= b_hi;
  [H] Theorem 3 in repaired form: the threshold t = phi_g(w_1) -
      (6/5) sd_g^hi/sqrt n is a *lower* bound of u_g(w_1,7/8) (Theorem QT of
      x10-o7-be-506), and then (L-2) Pr_S[A(w_1) < t] > 7/8 certifies that
      the union bound is vacuous; the note's literal threshold
      phi_g - (11/10) sd_g^lo/sqrt n is recorded separately;
  [I] Theorem 1: pointwise domination F_w(Y) >= phi(k(Y,A^L)) and the shift
      range, exhaustively over every read at L = 2, 3, 4 and every window;
  [J] the calculus behind Theorem 2: w^2 - b^2 = s^2 a exactly, and
      h(x) >= h_min at sample points by exact rational comparison;
  [K] cross-checks of imported mw values: D_A signs at four exception
      lengths and the best positive shift at L = 465;
  [L] the rational Phi bounds: the exact inequalities behind the constants.

Every block count is asserted; every failed check is fatal (SystemExit).
Memory: O(L) big integers (well under 1.5 GB); default run a few minutes.
"""

import itertools
import sys
from fractions import Fraction
from math import comb, isqrt

CHECKS = 0
BLOCKS = {}


def check(cond, msg, block="?"):
    global CHECKS
    CHECKS += 1
    BLOCKS[block] = BLOCKS.get(block, 0) + 1
    if not cond:
        raise SystemExit("FAIL [%s]: %s" % (block, msg))


# ------------------------------------------------------------ exact numbers

def pow10(e):
    return Fraction(10 ** e) if e >= 0 else Fraction(1, 10 ** (-e))


def order10(x):
    """E with 10^E <= |x| < 10^(E+1)."""
    x = abs(x)
    check(x > 0, "order10 of zero")
    e = 0
    while x >= pow10(e + 1):
        e += 1
    while x < pow10(e):
        e -= 1
    return e


def rel_bracket(x, rel=10 ** 6):
    """(lo,hi) with lo <= x <= hi, multiples of 10^e/rel, e = order10(x)."""
    if x == 0:
        return Fraction(0), Fraction(0)
    sign = -1 if x < 0 else 1
    a = abs(x)
    unit = pow10(order10(a))
    k = int(a / unit * rel)
    lo, hi = Fraction(k, rel) * unit, Fraction(k + 1, rel) * unit
    check(lo <= a <= hi, "rel_bracket containment")
    return (-hi, -lo) if sign < 0 else (lo, hi)


def sqrt_bracket(x, digits=50):
    """(lo,hi) rationals with lo <= sqrt(x) <= hi."""
    check(x >= 0, "sqrt of a negative number")
    if x == 0:
        return Fraction(0), Fraction(0)
    e = order10(x) // 2
    y = x / pow10(2 * e)              # in [1/10, 10)
    sc = 10 ** (2 * digits)
    v = (y.numerator * sc) // y.denominator
    lo = isqrt(v)
    hi = lo + 1
    check(Fraction(lo * lo) <= y * sc, "sqrt low")
    check(y * sc < Fraction(hi * hi), "sqrt high")
    return Fraction(lo, 10 ** digits) * pow10(e), Fraction(hi, 10 ** digits) * pow10(e)


# Rational bounds for normal probabilities: 3989/10000 < 1/sqrt(2 pi) < 2/5.
# The upper one needs 2 pi > 25/4 (pi > 25/8); the lower one needs
# 2 pi < (10000/3989)^2 = 6.2845..., which follows from pi < 355/113
# (2 pi = 6.2831...) but NOT from pi <= 22/7 (2 pi = 6.2857...).
INV_LO = Fraction(3989, 10000)
INV_HI = Fraction(2, 5)
INV_SHARP = Fraction(399, 1000)   # > 1/sqrt(2 pi): needs pi > 3.1392 (333/106)


def exp_poly(a, terms=90):
    """(lo,hi) for D(a) = int_0^a exp(-t^2/2) dt by the alternating series."""
    check(0 <= a <= Fraction(12, 5), "D scope")
    s = Fraction(0)
    term = a
    lo = hi = None
    for j in range(terms):
        if j:
            term = term * a * a * (2 * j - 1) / (2 * j * (2 * j + 1))
        s = s + term if j % 2 == 0 else s - term
        if j % 2 == 0:
            hi = s
        else:
            lo = s
        if term < Fraction(1, 10 ** 90):
            break
    check(lo is not None and hi is not None, "D terms")
    return lo, hi


def Phi_lo(z):
    if z >= 0:
        lo, _ = exp_poly(z)
        return Fraction(1, 2) + INV_LO * lo
    _, hi = exp_poly(-z)
    return Fraction(1, 2) - INV_HI * hi


def Phi_hi(z):
    if z >= 0:
        _, hi = exp_poly(z)
        return Fraction(1, 2) + INV_HI * hi
    lo, _ = exp_poly(-z)
    return Fraction(1, 2) - INV_LO * lo


def Phi_hi_sharp(z):
    """Upper bound with 399/1000 > 1/sqrt(2 pi) (needs pi > 3.1392)."""
    if z >= 0:
        _, hi = exp_poly(z)
        return Fraction(1, 2) + INV_SHARP * hi
    lo, _ = exp_poly(-z)
    return Fraction(1, 2) - INV_LO * lo


# ---------------------------------------------------------------- the pair

def pair(L):
    m = 2 * L + 12
    return L // 25, L + 6, m, 4 * m ** 4 * (m + 3)


def eta_of(L):
    K = L // 25
    return Fraction(59, 56) ** L / 59 ** (K + 1)


def alpha_of(L):
    return Fraction(59, 56) ** L


def windows(x, L):
    return [''.join(x[(i + j) % len(x)] for j in range(L)) for i in range(len(x))]


def hamming(a, b):
    return sum(1 for p, q in zip(a, b) if p != q)


def cpos(x):
    return [i for i, ch in enumerate(x) if ch == 'C']


def profile_brute(x, w, L):
    out = {}
    for v in windows(x, L):
        d = hamming(v, w)
        out[d] = out.get(d, 0) + 1
    return out


def profile_fast(x, w, L):
    """{d: count} from d(r) = cX(r) + cW - 2 overlap(r).

    cX(r) is the number of C's of x inside the start-r length-L window,
    cW the number of C's of w, and overlap(r) the number of aligned C
    pairs.  O((|C(x)| + |C(w)|) L + |C(x)| |C(w)|).
    """
    m = len(x)
    cX = [0] * m
    for p in cpos(x):
        for t in range(L):
            cX[(p - t) % m] += 1
    cW = len(cpos(w))
    overlap = {}
    for p in cpos(x):
        for q in cpos(w):
            r = (p - q) % m
            overlap[r] = overlap.get(r, 0) + 1
    out = {}
    for r in range(m):
        d = cX[r] + cW - 2 * overlap.get(r, 0)
        if d < 0:
            raise SystemExit("FAIL [?]: negative distance")
        out[d] = out.get(d, 0) + 1
    return out


def pair_words(L):
    S = 'A' * (L + 5) + 'C'
    g = 'A' * (L + 12) + 'C' + 'A' * (L - 2) + 'C'
    W = {'AL': 'A' * L, 'B': 'C' + 'A' * (L - 2) + 'C',
         'end0': 'C' + 'A' * (L - 1), 'endL': 'A' * (L - 1) + 'C'}
    if L >= 3:
        W['mid'] = 'A' + 'C' + 'A' * (L - 2)
    return S, g, W


# --------------------------------------------------------------- polynomials

def Ns_direct(L, d):
    """N_k = sum_i C(L-d,i) 19^(L-d-i) C(d,k-i) 59^(k-i) for every k."""
    out = [0] * (L + 1)
    Ci = 1
    Pi = 19 ** (L - d)
    for i in range(L - d + 1):
        for j in range(d + 1):
            if i + j <= L:
                out[i + j] += Ci * Pi * comb(d, j) * 59 ** j
        if i < L - d:
            Ci = Ci * (L - d - i) // (i + 1)
            Pi //= 19
    return out


def Ns_recurrence(L, d):
    """The three-term coefficient recurrence of (19+z)^(L-d)(1+59z)^d."""
    out = [0] * (L + 1)
    prev = 0
    cur = 19 ** (L - d)
    out[0] = cur
    for k in range(L):
        nxt = ((L + 1120 * d - 1122 * k) * cur + 59 * (L - k + 1) * prev) // (19 * (k + 1))
        out[k + 1] = nxt
        prev, cur = cur, nxt
    return out


def phi_bits(k, K):
    """(sign, exponent) of phi(k) = min_{|d|<=2} f(k+d), exact by value."""
    us = range(k - 2, k + 3)
    neg = [u for u in us if u > K and u % 2 == 1]
    if neg:
        return -1, min(neg)
    if any(u <= K for u in us):
        return 0, 0
    pos = [u for u in us if u > K]
    return (1, max(pos)) if pos else (0, 0)


def phi_value(k, K, alpha):
    sgn, e = phi_bits(k, K)
    return Fraction(0) if sgn == 0 else sgn * alpha / 59 ** e


def horner(Ns, base, K, mode):
    """Exact tail sums from Ns (see the module docstring).

    The phi modes need the full range k = 0..L: phi(k) is a minimum over the
    five shifts, so it is generally nonzero also for k <= K, where F itself
    is truncated.
    """
    L = len(Ns) - 1
    r = 0
    start = 0 if mode in ('phi', 'phi2') else K + 1
    for k in range(start, L + 1):
        if mode == 'G':
            r = r * base + ((-1) ** k) * Ns[k]
        elif mode == 'G2':
            r = r * base + Ns[k]
        else:
            sgn, e = phi_bits(k, K)
            if mode == 'phi':
                r = r * 59 if sgn == 0 else r * 59 + sgn * Ns[k] * 59 ** (2 - (e - k))
            else:
                r = r * 3481 if sgn == 0 else r * 3481 + Ns[k] * 3481 ** (2 - (e - k))
    return r


def full_horner(Ns, base, mode):
    L = len(Ns) - 1
    r = 0
    for k in range(0, L + 1):
        if mode == 'G':
            r = r * base + ((-1) ** k) * Ns[k]
        else:
            r = r * base + Ns[k]
    return r


def tail_by_i(L, d, K):
    """Second method for the base-59 tail: the partial-binomial decomposition."""
    # sum_{k>K} (-1)^k N_k 59^(L-k)
    #   = sum_i C(L-d,i) 19^(L-d-i) 59^(L-i) T_i,
    #     T_i = sum_{j=max(0,K-i+1)}^d (-1)^(i+j) C(d,j)
    tot = 0
    Ci = 1
    Pi = 19 ** (L - d)
    Qi = 59 ** L
    for i in range(L - d + 1):
        part = 0
        for j in range(max(0, K - i + 1), d + 1):
            part += ((-1) ** (i + j)) * comb(d, j)
        if part:
            tot += Ci * Pi * Qi * part
        if i < L - d:
            Ci = Ci * (L - d - i) // (i + 1)
            Pi //= 19
            Qi //= 59
    return tot


# ------------------------------------------------------------------- blocks

L_MAIN = 20000


def block_A():
    L = L_MAIN
    K, h, m, n = pair(L)
    check(K == 800, "K_L", "A")
    check(h == L + 6 and m == 2 * L + 12 and m == 2 * h, "lengths", "A")
    check(n == 410245525631200707804160, "n_L exact", "A")
    check(n == 4 * m ** 4 * (m + 3), "n_L form", "A")
    eta = eta_of(L)
    check(Fraction(671786, 100000) / 10 ** 966 <= eta <= Fraction(671787, 100000) / 10 ** 966,
          "eta bracket", "A")
    check(eta * (2 * L + 12) < 1, "inert upper side at L", "A")
    check(Fraction(1, m) > eta, "min p_g > eta", "A")
    for Ls in (24, 25, 49, 100, 20000):
        e = eta_of(Ls)
        if Ls == 24:
            check(e * (2 * Ls + 12) > 1, "inert side fails at L=24", "A")
        else:
            check(e * (2 * Ls + 12) < 1, "inert side holds at L=%d" % Ls, "A")
    # profile formula against brute force at L = 2..40 for every window type
    for Ls in range(2, 41):
        S, g, W = pair_words(Ls)
        Tg = set(windows(g, Ls))
        for name, w in W.items():
            pb = profile_brute(S, w, Ls)
            pf = profile_fast(S, w, Ls)
            check(pb == pf, "S profile brute = fast L=%d %s" % (Ls, name), "A")
            pb = profile_brute(g, w, Ls)
            pf = profile_fast(g, w, Ls)
            check(pb == pf, "g profile brute = fast L=%d %s" % (Ls, name), "A")
            check(sum(profile_fast(S, w, Ls).values()) == len(S), "S profile sum L=%d" % Ls, "A")
            check(sum(pf.values()) == len(g), "g profile sum L=%d" % Ls, "A")
        check(len(Tg) == (Ls + 2 if Ls >= 3 else 4), "window count L=%d" % Ls, "A")
        mult = {name: sum(1 for v in windows(g, Ls) if v == W[name]) for name in W}
        if Ls >= 3:
            check(mult['AL'] == 13 and mult['mid'] == 2 and mult['end0'] == 1
                  and mult['endL'] == 1 and mult['B'] == 1, "multiplicities L=%d" % Ls, "A")
    # L = 20000 profiles by the independent fast method
    S, g, W = pair_words(L)
    prof = {}
    for name, w in W.items():
        prof[('S', name)] = profile_fast(S, w, L)
        prof[('g', name)] = profile_fast(g, w, L)
    check(prof[('S', 'AL')] == {0: 6, 1: L}, "S at A^L", "A")
    check(prof[('g', 'AL')] == {0: 13, 1: 2 * L - 2, 2: 1}, "g at A^L", "A")
    check(prof[('S', 'mid')] == {0: 1, 1: 6, 2: L - 1}, "S at mid", "A")
    check(prof[('g', 'mid')] == {0: 2, 1: 13, 2: 2 * L - 4, 3: 1}, "g at mid", "A")
    check(prof[('S', 'end0')] == prof[('S', 'endL')] == {0: 1, 1: 6, 2: L - 1}, "S at ends", "A")
    check(prof[('g', 'end0')] == prof[('g', 'endL')] == {0: 1, 1: 14, 2: 2 * L - 3}, "g at ends", "A")
    check(prof[('S', 'B')] == {1: 2, 2: 6, 3: L - 2}, "S at B", "A")
    check(prof[('g', 'B')] == {0: 1, 1: 2, 2: 13, 3: 2 * L - 4}, "g at B", "A")
    return eta, prof


def block_B():
    for Ls in range(2, 13):
        for d in range(min(3, Ls) + 1):
            direct = Ns_direct(Ls, d)
            rec = Ns_recurrence(Ls, d)
            check(direct == rec, "N_k recurrence L=%d d=%d" % (Ls, d), "B")
            check(sum(direct) == 20 ** (Ls - d) * 60 ** d,
                  "P_d normalisation L=%d d=%d" % (Ls, d), "B")


def per_read_moments(L, K, blk):
    """G_d, G2_d (and for d = 0, 1 the phi moments) at one length."""
    G, G2 = {}, {}
    Ephi, E2phi = {}, {}
    for d in range(4):
        if d > L:
            G[d] = G2[d] = Fraction(0)
            continue
        Ns = Ns_direct(L, d)
        den = 20 ** (L - d) * 60 ** d
        check(sum(Ns) == den, "sum of coefficients d=%d L=%d" % (d, L), blk)
        check(full_horner(Ns, 59, 'G') == (1120 ** L if d == 0 else 0),
              "full base-59 identity d=%d L=%d" % (d, L), blk)
        check(full_horner(Ns, 3481, 'G2') == 66140 ** (L - d) * 3540 ** d,
              "full base-59^2 identity d=%d L=%d" % (d, L), blk)
        G[d] = alpha_of(L) * Fraction(horner(Ns, 59, K, 'G'), 59 ** L * den)
        G2[d] = alpha_of(L) ** 2 * Fraction(horner(Ns, 3481, K, 'G2'), 59 ** (2 * L) * den)
        if d <= 1:
            Ephi[d] = alpha_of(L) * Fraction(horner(Ns, 59, K, 'phi'), 59 ** (L + 2) * den)
            E2phi[d] = alpha_of(L) ** 2 * Fraction(horner(Ns, 59, K, 'phi2'),
                                                 59 ** (2 * L + 4) * den)
            check(tail_by_i(L, d, K) == horner(Ns, 59, K, 'G'),
                  "tail by i-form d=%d L=%d" % (d, L), blk)
    return G, G2, Ephi, E2phi


def window_moments(prof, G, G2, L):
    sizes = {'S': L + 6, 'g': 2 * L + 12}
    out = {}
    for (x, name), pd in prof.items():
        xlen = sizes[x]
        mu = sum(Fraction(c, xlen) * G[d] for d, c in pd.items())
        e2 = sum(Fraction(c, xlen) * G2[d] for d, c in pd.items())
        out[(x, name)] = (mu, e2 - mu * mu)
    return out


def block_CDE(eta, prof):
    L = L_MAIN
    K, h, m, n = pair(L)
    G, G2, Ephi, E2phi = per_read_moments(L, K, "C")
    check(G[0] != 0 and G[1] != 0 and G2[0] != 0, "G nonzero", "C")
    W = window_moments(prof, G, G2, L)
    for key, (mu, var) in W.items():
        check(var > 0, "positive variance %s" % (key,), "D")
    pins = {
        ('S', 'AL'): ('-2.338960', '-2.338950', '1.545907', '1.545908'),
        ('g', 'AL'): ('-2.338960', '-2.338950', '1.545908', '1.545909'),
        ('S', 'mid'): ('-1.879520', '-1.879510', '1.385802', '1.385803'),
        ('g', 'mid'): ('-1.879520', '-1.879510', '1.385802', '1.385803'),
        ('S', 'end0'): ('-1.879520', '-1.879510', '1.385802', '1.385803'),
        ('g', 'end0'): ('-1.879520', '-1.879510', '1.385801', '1.385802'),
        ('S', 'B'): ('-1.508590', '-1.508580', '1.241564', '1.241565'),
        ('g', 'B'): ('-1.508600', '-1.508590', '1.241566', '1.241567'),
    }
    for key, (mlo, mhi, slo, shi) in pins.items():
        mu, var = W[key]
        sdl, sdh = sqrt_bracket(var)
        check(Fraction(mlo) / 10 ** 12 * eta <= mu <= Fraction(mhi) / 10 ** 12 * eta,
              "mean pin %s" % (key,), "D")
        check(Fraction(slo) / 10 ** 6 * eta <= sdl and sdh <= Fraction(shi) / 10 ** 6 * eta,
              "sd pin %s" % (key,), "D")
    D_A = (G[0] - 2 * G[1] + G[2]) / m
    D_M = (G[1] - 2 * G[2] + G[3]) / m
    check(D_A < 0, "D_A < 0 at L", "D")
    check(D_M < 0, "D_M < 0 at L", "D")
    check(Fraction('-2.723960') / 10 ** 18 * eta <= D_A <= Fraction('-2.723950') / 10 ** 18 * eta,
          "D_A/eta pin", "D")
    check(Fraction('-2.212530') / 10 ** 18 * eta <= D_M <= Fraction('-2.212520') / 10 ** 18 * eta,
          "D_M/eta pin", "D")
    # phi moments under S at A^L
    E1 = Fraction(6, h) * Ephi[0] + Fraction(L, h) * Ephi[1]
    E2 = Fraction(6, h) * E2phi[0] + Fraction(L, h) * E2phi[1]
    V = E2 - E1 * E1
    check(V > 0, "Var[phi] > 0", "E")
    check(Fraction('-1.258910') / 10 ** 11 * eta <= E1 <= Fraction('-1.258900') / 10 ** 11 * eta,
          "E[phi]/eta pin", "E")
    sdl, sdh = sqrt_bracket(V)
    check(Fraction('3.547670') / 10 ** 6 * eta <= sdl and sdh <= Fraction('3.547680') / 10 ** 6 * eta,
          "sd_phi/eta pin", "E")
    check(E1 < W[('S', 'AL')][0], "E[phi] below mu_S(A^L)", "E")
    print("AUDIT E[phi]/eta = %s" % (rel_bracket(E1 / eta),))
    print("AUDIT sd_phi/eta = %s %s" % (rel_bracket(sdl / eta), rel_bracket(sdh / eta)))
    print("AUDIT (muS(AL)-E[phi])/eta = %s" % (rel_bracket((W[('S', 'AL')][0] - E1) / eta),))
    return W, E1, V


def block_F(W, eta):
    L = L_MAIN
    K, h, m, n = pair(L)
    zL = Fraction(11, 10)
    U = {}
    bmax = zL * (isqrt(n) + 1) / isqrt(n)
    for name in ('AL', 'mid', 'end0', 'B'):
        mu, var = W[('g', name)]
        sdg_lo = sqrt_bracket(var)[0]
        eps = 2 * eta / (sdg_lo * isqrt(n))       # >= rho/(sigma^3 sqrt n)
        check(Phi_hi(bmax) + eps < Fraction(7, 8), "quantile upper bound " + name, "F")
        U[name] = mu - zL * sdg_lo / isqrt(n)
        U2 = mu - Fraction(23, 20) * sdg_lo / isqrt(n)
        b2 = Fraction(23, 20) * (isqrt(n) + 1) / isqrt(n)
        # the 2/5 constant is too loose at 23/20; the sharper 399/1000 works
        check(not (Phi_hi(b2) + eps < Fraction(7, 8)), "2/5 is too loose at 23/20 " + name, "F")
        check(Phi_hi_sharp(b2) + eps < Fraction(7, 8), "quantile upper bound at 23/20 " + name, "F")
    c = max(U.values())
    check(c == U['B'], "c attained at B", "F")
    check(Fraction('-1.508600') / 10 ** 12 * eta <= c <= Fraction('-1.508590') / 10 ** 12 * eta,
          "c/eta pin", "F")
    print("AUDIT c/eta = %s" % (rel_bracket(c / eta),))
    return c


def block_G(W, eta, c, V, E1):
    L = L_MAIN
    K, h, m, n = pair(L)
    a = c - W[('S', 'AL')][0]
    check(a > 0, "a > 0", "G")
    s2 = 2 * eta
    b_lo, b_hi = sqrt_bracket(W[('S', 'AL')][1])
    # w = sqrt(b^2 + s2 a): a lower bracket from b_lo, an upper one from b_hi
    wlo = sqrt_bracket(b_lo * b_lo + s2 * a)[0]
    whi = sqrt_bracket(b_hi * b_hi + s2 * a)[1]
    check(wlo >= b_hi, "w_lo >= b_hi (monotonicity input)", "G")
    check(wlo <= sqrt_bracket(W[('S', 'AL')][1] + s2 * a)[0], "w_lo <= w", "G")
    lhs = a * s2 + (wlo - b_hi) ** 2
    rhs = Fraction(10 ** 4, isqrt(n)) * s2 * whi
    check(lhs > rhs, "h_min > 10^4/sqrt(n)", "G")
    check(lhs > 10 * rhs, "h_min with a factor 10", "G")
    z2_lo, z2_hi = rel_bracket(n * (c - E1) ** 2 / V)
    print("AUDIT z^2 = %s" % ((z2_lo, z2_hi),))
    check(Fraction(400198, 100000) * 10 ** 12 <= z2_lo and z2_hi <= Fraction(400199, 100000) * 10 ** 12,
          "z^2 in [4.00198e12, 4.00199e12]", "G")
    print("AUDIT a/eta = %s  b/eta = %s  w/eta = %s" % (
        rel_bracket(a / eta), rel_bracket(b_hi / eta), rel_bracket(whi / eta)))
    print("AUDIT lhs/rhs = %s" % (rel_bracket(lhs / rhs),))
    return a


def block_H(W, eta):
    L = L_MAIN
    K, h, m, n = pair(L)
    muS, varS = W[('S', 'mid')]
    mu_g, var_g = W[('g', 'mid')]
    sdg_lo, sdg_hi = sqrt_bracket(var_g)
    sdS_lo, sdS_hi = sqrt_bracket(varS)
    # repaired threshold: Theorem QT at z = 6/5 gives u_g(w_1,7/8) >= t
    t = mu_g - Fraction(6, 5) * sdg_hi / isqrt(n)
    eps_g = 2 * eta / (sdg_lo * isqrt(n))
    check(Phi_lo(Fraction(6, 5)) - eps_g >= Fraction(7, 8), "QT hypothesis at 6/5", "H")
    check(t - muS < 0, "t below the S mean", "H")
    # z = sqrt(n) N / sigma with N < 0: the most negative value is at
    # sqrt(n) <= isqrt(n)+1 and sigma >= sdS_lo, so this is a LOWER bound.
    zt_lo = (isqrt(n) + 1) * (t - muS) / sdS_lo
    check(-zt_lo <= Fraction(12, 5), "a_hi scope", "H")
    zt_lo_short = rel_bracket(zt_lo)[0]        # Phi is increasing: use a lower end
    check(zt_lo_short <= zt_lo, "short bracket below", "H")
    eps_S = 2 * eta / (sdS_lo * isqrt(n))
    plo = Phi_lo(zt_lo_short)
    check((L - 2) * (plo - eps_S) > Fraction(7, 8), "union bound vacuous", "H")
    print("AUDIT repaired z_S lower = %s, Phi_lo = %s, (L-2)(Phi-eps) = %s" % (
        rel_bracket(zt_lo), float(plo), float((L - 2) * (plo - eps_S))))
    # the note's literal threshold U = mu_g - (11/10) sdg_lo/isqrt(n)
    U = mu_g - Fraction(11, 10) * sdg_lo / isqrt(n)
    zS_lo = (isqrt(n) + 1) * (U - muS) / sdS_lo
    zS_hi = isqrt(n) * (U - muS) / sdS_hi
    check(Fraction(-2123, 1000) <= zS_lo <= Fraction(-2122, 1000), "note z_S lower pin", "H")
    zt_hi = isqrt(n) * (t - muS) / sdS_hi
    check(Fraction(-2223, 1000) <= zt_lo and zt_hi <= Fraction(-2222, 1000), "repaired z_S pin", "H")
    print("AUDIT note z_S: lo=%s hi=%s" % (rel_bracket(zS_lo), rel_bracket(zS_hi)))
    print("AUDIT note z_S <= -2122/1000 ? %s" % (zS_hi <= Fraction(-2122, 1000),))
    check(U > t, "the literal U is above the QT lower bound", "H")
    zS_short = rel_bracket(zS_lo)[0]
    check(Phi_lo(zS_short) >= Fraction(155, 10000), "Phi lower pin", "H")


def block_I():
    for Ls in (2, 3, 4):
        S, g, W = pair_words(Ls)
        K = Ls // 25
        alpha = alpha_of(Ls)
        Tg = set(windows(g, Ls))
        reads = [''.join(r) for r in itertools.product('ACGT', repeat=Ls)]
        for Y in reads:
            k0 = hamming(Y, 'A' * Ls)
            ph = phi_value(k0, K, alpha)
            for w in Tg:
                kw = hamming(Y, w)
                check(-2 <= kw - k0 <= 2, "shift range L=%d" % Ls, "I")
                fv = Fraction(0) if kw <= K else alpha * Fraction((-1) ** kw, 59 ** kw)
                check(fv >= ph, "pointwise domination L=%d" % Ls, "I")


def block_J(W, eta, c):
    L = L_MAIN
    K, h, m, n = pair(L)
    a = c - W[('S', 'AL')][0]
    s2 = 2 * eta
    b_lo, b_hi = sqrt_bracket(W[('S', 'AL')][1])
    wlo = sqrt_bracket(b_lo * b_lo + s2 * a)[0]
    whi = sqrt_bracket(b_hi * b_hi + s2 * a)[1]
    check(wlo >= b_hi, "w_lo >= b_hi", "J")
    check(wlo <= sqrt_bracket(W[('S', 'AL')][1] + s2 * a)[0], "w_lo <= w", "J")
    s_lo, s_hi = sqrt_bracket(s2)
    # h(x) >= (a+x)/den_hi and h_min <= N_hi/(s2*wlo)
    N_hi = a * s2 + (whi - b_lo) ** 2
    for x in (Fraction(0), eta / 1000, eta / 10, eta, 2 * eta):
        _, sx_hi = sqrt_bracket(x)
        den_hi = b_hi + s_hi * sx_hi
        check((a + x) / den_hi >= N_hi / (s2 * wlo), "h(x) >= h_min at x/eta=%s" % (x / eta,), "J")


def block_K():
    da_sign = {398: -1, 420: 1, 465: 1, 576: 1}
    mid_neg = {420, 465}
    for Ls in (398, 420, 465, 576):
        K, h, m, n = pair(Ls)
        G, G2, _, _ = per_read_moments(Ls, K, "K")
        DA = (G[0] - 2 * G[1] + G[2]) / m
        check((1 if DA > 0 else -1) == da_sign[Ls], "D_A sign L=%d" % Ls, "K")
        S, g, Wd = pair_words(Ls)
        prof = {}
        for name, w in Wd.items():
            prof[('S', name)] = profile_fast(S, w, Ls)
            prof[('g', name)] = profile_fast(g, w, Ls)
        Wm = window_moments(prof, G, G2, Ls)
        shifts = {}
        for name in Wd:
            muS, varS = Wm[('S', name)]
            mug, _ = Wm[('g', name)]
            shifts[name] = (mug - muS) * isqrt(n) / sqrt_bracket(varS)[0]
        if Ls in mid_neg:
            check(shifts['mid'] < 0, "w_1 shift negative L=%d" % Ls, "K")
        if Ls == 465:
            best = max(v for v in shifts.values() if v > 0)
            check(Fraction(1284, 1000) <= best <= Fraction(1285, 1000), "best positive shift 465", "K")
            print("AUDIT L=465 best positive shift = %s" % (rel_bracket(best),))


def block_L():
    # 3989/10000 < 1/sqrt(2 pi) needs 2 pi < (10000/3989)^2; pi < 355/113.
    check(Fraction(10000, 3989) ** 2 > 2 * Fraction(355, 113),
          "pi < 355/113 gives the lower constant", "L")
    # 1/sqrt(2 pi) < 2/5 needs 2 pi > 25/4; pi > 25/8.
    check(Fraction(25, 4) < 2 * Fraction(333, 106), "pi > 25/8 via 333/106", "L")
    check(Fraction(1000, 399) ** 2 < 2 * Fraction(333, 106),
          "pi > 3.1392 gives the sharp constant", "L")
    check(Phi_hi_sharp(Fraction(23, 20)) < Fraction(7, 8), "Phi(23/20) < 7/8 sharp", "L")
    check(not (Phi_hi(Fraction(23, 20)) < Fraction(7, 8)), "2/5 too loose at 23/20", "L")
    check(Phi_lo(Fraction(6, 5)) >= Fraction(7, 8) + Fraction(1, 1000), "Phi(6/5) >= 7/8 + 1/1000", "L")
    check(Phi_hi(Fraction(11, 10)) < Fraction(7, 8), "Phi(11/10) < 7/8", "L")


def block_M():
    """The numeric core of Theorem HC (imported audited in Theorem 4)."""
    L = L_MAIN
    K, h, m, n = pair(L)
    N = comb(L, K + 1) * 19 ** (L - K - 1)
    TL = Fraction(N, 20 ** L)
    check(TL == Fraction(Ns_direct(L, 0)[K + 1], 20 ** L), "T_L from the coefficients", "M")
    check(TL * 2 ** (L // 1000) <= 1, "T_L <= 2^{-L/1000}", "M")
    check(Fraction(103, 100) * TL < Fraction(1, 24 * L), "trace bound < 1/(24L)", "M")
    print("AUDIT T_L ~ 1e%d, (103/100)T_L/(1/(24L)) ~ %s" % (
        order10(TL), rel_bracket(Fraction(103, 100) * TL * 24 * L)))


def main():
    print("verify_506_x10_o7_orthant_audit: start")
    eta, prof = block_A()
    block_B()
    W, E1, V = block_CDE(eta, prof)
    c = block_F(W, eta)
    block_G(W, eta, c, V, E1)
    block_H(W, eta)
    block_I()
    block_J(W, eta, c)
    block_K()
    block_L()
    block_M()
    print("blocks:", " ".join("%s=%d" % (b, BLOCKS[b]) for b in sorted(BLOCKS)), "total", CHECKS)
    return 0


if __name__ == '__main__':
    sys.exit(main())
