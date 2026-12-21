#!/usr/bin/env python3
"""Exact verifier for x10-o7-orthant-506.md (#506 milestone 2, leaf O7, E27).

Standard library only; integers and fractions.Fraction only; no randomness;
no floating point in any decision; own code, no code shared with any other
506 verifier.

What it checks, exactly and fatally:

  [A] the setting pins: L = 20000, K_L = 800, h = 20006, m = 40012, n_L,
      the exact bracket 6.71786e-966 <= eta_L <= 6.71787e-966, the inert
      upper side eta_L (2L+12) < 1, and the pair profile sums;
  [B] the per-read closed forms (mw Lemmas 4.1-4.3, repaired R-O7MW-4)
      against the direct binomial convolution at L = 2..12, d <= 3,
      including the normalisation of P_d;
  [C] the exact window moments at L = 20000 for the four window types,
      pinned by rational brackets relative to eta_L and eta_L^2;
  [D] the phi-coupling moments E[phi], Var[phi] under the S-read law at
      A^L, and the exact obstruction z = sqrt(n)(c-E[phi])/sd in
      [2000494, 2000498] (z ~ 2.0005e6);
  [E] the union-bound obstruction: the L-2 middle windows alone carry a
      certified S-failure mass > 7/8;
  [F] cross-checks against audited mw values (Table 1 D_A signs, R-O7MW-1
      shift signs and |shift| >= 60 at the fourteen exceptions, the best
      positive shift 1.284113 at L = 465), and that the phi route fails at
      L = 464, 465, 466, 600, 601 with z > 10;
  [G] pointwise domination F_w(Y) >= phi(k(Y,A^L)) for every read and
      window, the exact mixture moments and the orthant containment at
      n = 1, by full read enumeration at L = 3, 4;
  [H] semantic mutations: each mutation of a computed object is detected
      by the corresponding check.

Every block count is asserted; every failed check raises SystemExit.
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


# ---------------------------------------------------------------- exact tools

def pow10(e):
    return Fraction(10 ** e) if e >= 0 else Fraction(1, 10 ** (-e))


def exp10(x):
    """E with 10^E <= |x| < 10^(E+1), exact."""
    x = abs(x)
    check(x > 0, "exp10 of zero")
    e = 0
    if x >= 1:
        while x >= pow10(e + 1):
            e += 1
    else:
        while x < pow10(e):
            e -= 1
    return e


def bracket(x, rel=100000):
    """(lo, hi): lo <= x <= hi, adjacent multiples of 10^e/rel."""
    if x == 0:
        return Fraction(0), Fraction(0)
    s = -1 if x < 0 else 1
    a = abs(x)
    unit = pow10(exp10(a))
    k = int(a / unit * rel)
    lo, hi = Fraction(k, rel) * unit, Fraction(k + 1, rel) * unit
    check(lo <= a <= hi, "bracket containment")
    return (-hi, -lo) if s < 0 else (lo, hi)


def sqrt_bracket(x, digits=40):
    """(lo, hi) rationals with lo <= sqrt(x) <= hi."""
    check(x >= 0, "sqrt of a negative rational")
    if x == 0:
        return Fraction(0), Fraction(0)
    q = exp10(x) // 2
    y = x / pow10(2 * q)          # in [1/10, 10)
    sc = 10 ** (2 * digits)
    v = (y.numerator * sc) // y.denominator
    lo = isqrt(v)
    hi = lo + 1
    check(Fraction(lo * lo) <= y * sc, "sqrt lower bracket")
    check(y * sc < Fraction(hi * hi), "sqrt upper bracket")
    return Fraction(lo, 10 ** digits) * pow10(q), Fraction(hi, 10 ** digits) * pow10(q)


def D_bounds(a, terms=64):
    """(lo, hi) for D(a) = sum_j (-1)^j a^(2j+1)/(2^j j! (2j+1)), 0 <= a <= 12/5.

    Phi(z) = 1/2 + D(z)/sqrt(2 pi) for z >= 0; the terms decrease because
    a^2/6 <= (12/5)^2/6 = 24/25 < 1.
    """
    check(0 <= a <= Fraction(12, 5), "D_bounds scope")
    s = Fraction(0)
    term = a
    lo = hi = None
    for j in range(terms):
        if j > 0:
            term = term * a * a * (2 * j - 1) / (2 * j * (2 * j + 1))
        s = s + term if j % 2 == 0 else s - term
        if j % 2 == 0:
            hi = s
        else:
            lo = s
        if term < Fraction(1, 10 ** 80):
            break
    check(lo is not None and hi is not None, "D_bounds terms")
    return lo, hi


INV_SQRT_2PI_LO = Fraction(3989, 10000)   # < 1/sqrt(2 pi): needs pi < 3.14227
INV_SQRT_2PI_HI = Fraction(2, 5)          # > 1/sqrt(2 pi): needs pi > 25/8


def Phi_lo(z):
    """A rational lower bound of Phi(z) for z in [-12/5, 12/5]."""
    if z >= 0:
        Dlo, _ = D_bounds(z)
        return Fraction(1, 2) + INV_SQRT_2PI_LO * Dlo
    a = -z
    _, Dhi = D_bounds(a)
    return Fraction(1, 2) - INV_SQRT_2PI_HI * Dhi


def Phi_hi(z):
    """A rational upper bound of Phi(z) for z in [-12/5, 12/5]."""
    if z >= 0:
        _, Dhi = D_bounds(z)
        return Fraction(1, 2) + INV_SQRT_2PI_HI * Dhi
    a = -z
    Dlo, _ = D_bounds(a)
    return Fraction(1, 2) - INV_SQRT_2PI_LO * Dlo


# ------------------------------------------------------------- pair objects

def pair(L):
    K = L // 25
    h = L + 6
    m = 2 * L + 12
    n = 4 * m ** 4 * (m + 3)
    return K, h, m, n


def eta_of(L):
    K = L // 25
    return Fraction(59, 56) ** L / 59 ** (K + 1)


def per_read_moments(L, K):
    """G_d = E[F_w|d], G2_d = E[F_w^2|d] for d = 0..3 (mw Lemma 4.2)."""
    alpha = Fraction(59, 56) ** L
    alpha2 = alpha * alpha
    A0 = Fraction(19, 20) + Fraction(1, 20) / 59 ** 2
    B0 = Fraction(1, 60) + Fraction(59, 60) / 59 ** 2
    pow59 = [1] * (2 * K + 2)
    for j in range(1, 2 * K + 2):
        pow59[j] = pow59[j - 1] * 59
    G, G2 = {}, {}
    for d in range(4):
        if d > L:            # only d <= L can occur as a clean-window distance
            G[d] = G2[d] = Fraction(0)
            continue
        den = 20 ** (L - d) * 60 ** d
        P19 = 19 ** (L - d)
        S1 = 0
        S2 = 0
        for k in range(0, K + 1):
            N = 0
            for i in range(max(0, k - d), min(k, L - d) + 1):
                N += comb(L - d, i) * (P19 // 19 ** i) * comb(d, k - i) * pow59[k - i]
            S1 += (-1) ** k * N * pow59[K - k]
            S2 += N * pow59[2 * (K - k)]
        s1 = Fraction(S1, pow59[K] * den)
        s2 = Fraction(S2, pow59[2 * K] * den)
        efull1 = Fraction(56, 59) ** L if d == 0 else Fraction(0)
        efull2 = A0 ** (L - d) * B0 ** d
        G[d] = alpha * (efull1 - s1)
        G2[d] = alpha2 * (efull2 - s2)
    return G, G2, alpha


def P_d_num(L, d, k):
    """Numerator of P_d(k) over 20^{L-d} 60^d (direct convolution)."""
    s = 0
    for i in range(max(0, k - d), min(k, L - d) + 1):
        s += comb(L - d, i) * 19 ** (L - d - i) * comb(d, k - i) * 59 ** (k - i)
    return s


def window_profiles(L):
    """(length, [(d, count)]) per window type (mw Lemma 3.3 profile table)."""
    return {
        'AL_S': (L + 6, [(0, 6), (1, L)]),
        'AL_g': (2 * L + 12, [(0, 13), (1, 2 * L - 2), (2, 1)]),
        'mid_S': (L + 6, [(0, 1), (1, 6), (2, L - 1)]),
        'mid_g': (2 * L + 12, [(0, 2), (1, 13), (2, 2 * L - 4), (3, 1)]),
        'end_S': (L + 6, [(0, 1), (1, 6), (2, L - 1)]),
        'end_g': (2 * L + 12, [(0, 1), (1, 14), (2, 2 * L - 3)]),
        'B_S': (L + 6, [(1, 2), (2, 6), (3, L - 2)]),
        'B_g': (2 * L + 12, [(0, 1), (1, 2), (2, 13), (3, 2 * L - 4)]),
    }


def window_moments(L, G, G2):
    out = {}
    for name, (xlen, prof) in window_profiles(L).items():
        mu = sum(Fraction(c, xlen) * G[d] for d, c in prof)
        var = sum(Fraction(c, xlen) * G2[d] for d, c in prof) - mu * mu
        out[name] = (mu, var)
    return out


def phi_sign_exp(k, K):
    """phi(k) = min_{|d|<=2} f(k+d) = alpha * sign / 59^e (0 if truncated).

    The minimum is compared by value alpha*sgn/59^e, not by exponent: a
    negative term always beats a positive one, the smallest odd exponent
    is the most negative, and the largest even exponent is the smallest
    positive one.  A zero from a truncated shift beats every positive term
    (repair R-O7OR-4: the earlier version missed the zero, which changes
    phi only when K is odd and k = K-1, and never at L = 20000 where
    K = 800 is even).
    """
    best = None
    zero = False
    for d in range(-2, 3):
        u = k + d
        if u <= K:
            zero = True
            continue
        sgn, e = (-1) ** u, u
        if best is None:
            best = (sgn, e)
        elif sgn < 0 and best[0] > 0:
            best = (sgn, e)
        elif sgn < 0 and best[0] < 0 and e < best[1]:
            best = (sgn, e)
        elif sgn > 0 and best[0] > 0 and e > best[1]:
            best = (sgn, e)
    if best is None:
        return (0, 0)
    if best[0] > 0 and zero:
        return (0, 0)
    return best


_PHI_CACHE = {}


def phi_moments_slow(L, K, alpha):
    """(E[phi], Var[phi]) by the direct big-integer sum (reference, small L)."""
    Emax = L + 2
    out = {}
    for d in (0, 1):
        den = 20 ** (L - d) * 60 ** d
        S1 = 0
        S2 = 0
        for k in range(0, L + 1):
            N = _P_num(L, d, k)
            sgn, e = phi_sign_exp(k, K)
            if sgn == 0:
                continue
            S1 += sgn * N * 59 ** (Emax - e)
            S2 += N * 59 ** (2 * (Emax - e))
        out[d] = (Fraction(S1, 59 ** Emax * den), Fraction(S2, 59 ** (2 * Emax) * den))
    h = L + 6
    E1 = alpha * (Fraction(6, h) * out[0][0] + Fraction(L, h) * out[1][0])
    E2 = alpha * alpha * (Fraction(6, h) * out[0][1] + Fraction(L, h) * out[1][1])
    return E1, E2 - E1 * E1


def _P_num(L, d, k):
    """Numerator of P_d(k) over 20^{L-d} 60^d, direct."""
    s = 0
    for i in range(max(0, k - d), min(k, L - d) + 1):
        s += comb(L - d, i) * 19 ** (L - d - i) * comb(d, k - i) * 59 ** (k - i)
    return s


def phi_moments(L, K, alpha):
    """(E[phi], Var[phi]) under the S-read law at A^L: profile (6 at 0, L at 1).

    Horner form: with e(k) = k + delta(k) the exponent of the minimal term,
    S1 = 59^{Emax-L} H, H = sum_k c_k 59^{L-k}, c_k = sgn(k) N(k) 59^{-delta(k)},
    and H is evaluated by Horner with the small multiplier 59; likewise
    S2 = 59^{2(Emax-L)} H2 with H2 by Horner at base 59^2 = 3481.
    """
    if (L, K) in _PHI_CACHE:
        return _PHI_CACHE[(L, K)]
    Emax = L + 2
    out = {}
    for d in (0, 1):
        den = 20 ** (L - d) * 60 ** d
        H = 0
        H2 = 0
        C = 1                 # C(L-1,k)
        Cprev = 0             # C(L-1,k-1)
        P = 19 ** (L - d)     # 19^{L-d-k} or 19^{L-1-k}
        for k in range(0, L + 1):
            if d == 0:
                N = C * P
                if k < L:
                    C = C * (L - k) // (k + 1)
                    P //= 19
            else:
                if k == L:
                    N = 59
                else:
                    N = P * (C + 59 * 19 * Cprev)
                    Cprev = C
                    C = C * (L - 1 - k) // (k + 1)
                    P //= 19
            sgn, e = phi_sign_exp(k, K)
            if sgn == 0:
                c = 0
                c2 = 0
            else:
                delta = e - k
                # keep integers: c = sgn N 59^{2-delta} / 59^2, c2 = N 59^{4-2delta} / 59^4
                c = sgn * N * 59 ** (2 - delta)
                c2 = N * 59 ** (4 - 2 * delta)
            H = H * 59 + c
            H2 = H2 * 3481 + c2
        out[d] = (Fraction(H, 59 ** Emax * den), Fraction(H2, 59 ** (2 * Emax) * den))
    h = L + 6
    E1 = alpha * (Fraction(6, h) * out[0][0] + Fraction(L, h) * out[1][0])
    E2 = alpha * alpha * (Fraction(6, h) * out[0][1] + Fraction(L, h) * out[1][1])
    _PHI_CACHE[(L, K)] = (E1, E2 - E1 * E1)
    return _PHI_CACHE[(L, K)]


# ------------------------------------------------------------------- blocks

L_MAIN = 20000


def block_A():
    L = L_MAIN
    K, h, m, n = pair(L)
    check(K == 800, "K_L = 800", "A")
    check(h == 20006, "h = L+6", "A")
    check(m == 40012, "m = 2L+12", "A")
    check(m == 2 * h, "m = 2h", "A")
    check(n == 410245525631200707804160, "n_L value", "A")
    check(n == 4 * m ** 4 * (m + 3), "n_L form", "A")
    eta = eta_of(L)
    check(Fraction(671786, 100000) / 10 ** 966 <= eta, "eta lower pin", "A")
    check(eta <= Fraction(671787, 100000) / 10 ** 966, "eta upper pin", "A")
    check(eta * (2 * L + 12) < 1, "inert upper side", "A")
    for name, (xlen, prof) in window_profiles(L).items():
        check(sum(c for _, c in prof) == xlen, "profile sum " + name, "A")
    return eta


def block_B():
    for L in range(2, 13):
        K = L // 25
        G, G2, alpha = per_read_moments(L, K)
        A0 = Fraction(19, 20) + Fraction(1, 20) / 59 ** 2
        B0 = Fraction(1, 60) + Fraction(59, 60) / 59 ** 2
        for d in range(min(3, L) + 1):
            den = 20 ** (L - d) * 60 ** d
            S1 = Fraction(0)
            S2 = Fraction(0)
            for k in range(0, K + 1):
                N = P_d_num(L, d, k)
                S1 += Fraction((-1) ** k, 59 ** k) * Fraction(N, den)
                S2 += Fraction(1, 59 ** (2 * k)) * Fraction(N, den)
            efull1 = Fraction(56, 59) ** L if d == 0 else Fraction(0)
            efull2 = A0 ** (L - d) * B0 ** d
            check(G[d] == alpha * (efull1 - S1), "G_d closed form L=%d d=%d" % (L, d), "B")
            check(G2[d] == alpha * alpha * (efull2 - S2), "G2_d closed form L=%d d=%d" % (L, d), "B")
            check(sum(Fraction(P_d_num(L, d, k), den) for k in range(L + 1)) == 1,
                  "P_d normalisation L=%d d=%d" % (L, d), "B")
    # the Horner summation against the direct big-integer sum
    for L in (2, 3, 4, 5, 8, 10, 25):
        K = L // 25
        alpha = Fraction(59, 56) ** L
        check(phi_moments(L, K, alpha) == phi_moments_slow(L, K, alpha),
              "phi Horner = direct L=%d" % L, "B")


def block_C(G, G2, eta):
    L = L_MAIN
    W = window_moments(L, G, G2)
    for name in ('AL_S', 'AL_g', 'mid_S', 'mid_g', 'end_S', 'end_g', 'B_S', 'B_g'):
        check(W[name][1] > 0, "positive variance " + name, "C")
    # exact pins (mu/eta and sd/eta brackets, five significant digits)
    pins = {
        'AL_S': ('-2.338960', '-2.338950', '1.545907', '1.545908'),
        'AL_g': ('-2.338960', '-2.338950', '1.545908', '1.545909'),
        'mid_S': ('-1.879520', '-1.879510', '1.385802', '1.385803'),
        'mid_g': ('-1.879520', '-1.879510', '1.385802', '1.385803'),
        'end_S': ('-1.879520', '-1.879510', '1.385802', '1.385803'),
        'end_g': ('-1.879520', '-1.879510', '1.385801', '1.385802'),
        'B_S': ('-1.508590', '-1.508580', '1.241564', '1.241565'),
        'B_g': ('-1.508600', '-1.508590', '1.241566', '1.241567'),
    }
    for name, (mlo, mhi, slo, shi) in pins.items():
        mu, var = W[name]
        sdl, sdh = sqrt_bracket(var)
        check(Fraction(mlo) / 10 ** 12 * eta <= mu <= Fraction(mhi) / 10 ** 12 * eta,
              "mean pin " + name, "C")
        check(Fraction(slo) / 10 ** 6 * eta <= sdl and sdh <= Fraction(shi) / 10 ** 6 * eta,
              "sd pin " + name, "C")
    # the exact sign structure at L = 20000
    D_A = (G[0] - 2 * G[1] + G[2]) / (2 * L + 12)
    D_M = (G[1] - 2 * G[2] + G[3]) / (2 * L + 12)
    check(D_A < 0, "D_A < 0", "C")
    check(D_M < 0, "D_M < 0", "C")
    check(Fraction('-2.723960') / 10 ** 18 * eta <= D_A <= Fraction('-2.723950') / 10 ** 18 * eta,
          "D_A/eta pin", "C")
    check(Fraction('-2.212530') / 10 ** 18 * eta <= D_M <= Fraction('-2.212520') / 10 ** 18 * eta,
          "D_M/eta pin", "C")
    return W


def block_D(W, eta):
    L = L_MAIN
    K, h, m, n = pair(L)
    alpha = Fraction(59, 56) ** L
    E1, V = phi_moments(L, K, alpha)
    check(V > 0, "positive Var[phi]", "D")
    sdl, sdh = sqrt_bracket(V)
    zL = Fraction(11, 10)
    check(Phi_hi(zL) < Fraction(7, 8), "Phi(11/10) < 7/8", "D")
    c = None
    for name in ('AL_g', 'mid_g', 'end_g', 'B_g'):
        mu, var = W[name]
        sdg = sqrt_bracket(var)[0]
        eps = Fraction(3) * eta / (sdg * isqrt(n))   # 3*eta: |F|,|mu| <= eta
        check(Phi_hi(zL) + eps < Fraction(7, 8), "quantile strictness " + name, "D")
        U = mu - zL * sdg / isqrt(n)
        c = U if c is None or U > c else c
    z2_lo, z2_hi = bracket(n * (c - E1) ** 2 / V)
    if '--report' in sys.argv:
        print("REPORT eta=%s" % (bracket(eta),))
        print("REPORT Ephi/eta=%s sdphi/eta=%s" % (bracket(E1 / eta), bracket(sdl / eta)))
        print("REPORT c/eta=%s z2=%s" % (bracket(c / eta), (z2_lo, z2_hi)))
    # pins
    check(Fraction('-1.258910') / 10 ** 11 * eta <= E1 <= Fraction('-1.258900') / 10 ** 11 * eta,
          "E[phi]/eta pin", "D")
    check(Fraction('3.547670') / 10 ** 6 * eta <= sdl and sdh <= Fraction('3.547680') / 10 ** 6 * eta,
          "sd_phi/eta pin", "D")
    check(c == W['B_g'][0] - zL * sqrt_bracket(W['B_g'][1])[0] / isqrt(n),
          "c is attained at B", "D")
    check(Fraction('-1.508600') / 10 ** 12 * eta <= c <= Fraction('-1.508590') / 10 ** 12 * eta,
          "c/eta pin", "D")
    zlo = sqrt_bracket(z2_lo)[0]
    zhi = sqrt_bracket(z2_hi)[1]
    check(2000494 <= zlo and zhi <= 2000498, "z pin", "D")
    check(zlo > 10 ** 6, "z > 10^6", "D")
    return E1, V, c, zL


def block_E(W, eta):
    L = L_MAIN
    K, h, m, n = pair(L)
    zL = Fraction(6, 5)
    muS, varS = W['mid_S']
    mu_g, var_g = W['mid_g']
    sdg_lo, sdg_hi = sqrt_bracket(var_g)
    sdSlo, sdShi = sqrt_bracket(varS)
    eps_g = 3 * eta / (sdg_lo * isqrt(n))
    # repair R-O7OR-2: t below is a LOWER bound of u_g(w_1,7/8)
    # (Theorem QT of x10-o7-be at z = 6/5), not an upper bound.
    check(Phi_lo(zL) - eps_g >= Fraction(7, 8), "QT hypothesis at 6/5", "E")
    t = mu_g - zL * sdg_hi / isqrt(n)
    check(t - muS < 0, "t below the S mean", "E")
    zS = Fraction(isqrt(n) + 1) * (t - muS) / sdSlo
    check(Fraction(-2223, 1000) <= zS <= Fraction(-2222, 1000), "z_S(mid) pin", "E")
    a_hi = Fraction(2223, 1000)
    check(-zS <= a_hi, "a_hi is an upper bound", "E")
    Dlo, Dhi = D_bounds(a_hi)
    Phi_lo_mid = Fraction(1, 2) - INV_SQRT_2PI_HI * Dhi
    eps = 3 * eta / (sdSlo * isqrt(n))
    check(Phi_lo_mid >= Fraction(118, 10000), "Phi lower pin", "E")
    check((L - 2) * (Phi_lo_mid - eps) > Fraction(7, 8), "union bound obstruction", "E")


def block_F():
    EX = [398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576]
    DA_SIGN = {398: -1, 420: 1, 421: -1, 443: 1, 465: 1, 487: -1,
               509: 1, 510: -1, 531: -1, 532: 1, 553: 1, 554: -1, 575: -1, 576: 1}
    MID_NEG = {420, 421, 465, 509, 510, 553, 554}
    best465 = None
    for L in EX:
        K, h, m, n = pair(L)
        G, G2, _ = per_read_moments(L, K)
        W = window_moments(L, G, G2)
        DA = (G[0] - 2 * G[1] + G[2]) / m
        check((1 if DA > 0 else -1) == DA_SIGN[L], "D_A sign L=%d" % L, "F")
        shifts = {}
        for base in ('AL', 'mid', 'end', 'B'):
            muS, varS = W[base + '_S']
            mug, _ = W[base + '_g']
            sdl, _ = sqrt_bracket(varS)
            d = mug - muS
            # |shift| >= isqrt(n) |d| / sd_S: sqrt(n) >= isqrt(n), sd_S >= sdl
            shifts[base] = (1 if d > 0 else -1) * (isqrt(n) * abs(d) / sdl)
        if L in MID_NEG:
            check(shifts['mid'] < 0, "w_1 shift negative L=%d" % L, "F")
        else:
            check(shifts['mid'] > 0, "w_1 shift positive L=%d" % L, "F")
        check(abs(shifts['mid']) >= 60, "|shift(w_1)| >= 60 L=%d" % L, "F")
        if L == 465:
            best465 = max(v for v in shifts.values() if v > 0)
    check(Fraction(1284, 1000) <= best465 <= Fraction(1285, 1000), "best positive shift at 465", "F")
    # the phi route fails at L = 464, 465, 466, 600, 601 (z > 10)
    for L in (464, 465, 466, 600, 601):
        K, h, m, n = pair(L)
        G, G2, alpha = per_read_moments(L, K)
        W = window_moments(L, G, G2)
        E1, V = phi_moments(L, K, alpha)
        zL = Fraction(11, 10)
        c = None
        for name in ('AL_g', 'mid_g', 'end_g', 'B_g'):
            mu, var = W[name]
            sdg = sqrt_bracket(var)[0]
            U = mu - zL * sdg / isqrt(n)
            c = U if c is None or U > c else c
        check(c > E1, "c above E[phi] L=%d" % L, "F")
        z2 = n * (c - E1) ** 2 / V
        check(z2 > 100, "z > 10 L=%d" % L, "F")


def block_G():
    for L in (3, 4):
        K = L // 25
        alpha = Fraction(59, 56) ** L
        S = 'A' * (L + 5) + 'C'
        g = 'A' * (L + 12) + 'C' + 'A' * (L - 2) + 'C'
        def windows(x):
            return [''.join(x[(i + j) % len(x)] for j in range(L)) for i in range(len(x))]
        WS, Wg = windows(S), windows(g)
        Tg = sorted(set(Wg))
        reads = [''.join(r) for r in itertools.product('ACGT', repeat=L)]
        def f(k):
            if k <= K:
                return Fraction(0)
            return alpha * Fraction((-1) ** k, 59 ** k)
        def phi(k):
            return min(f(k + d) for d in range(-2, 3))
        # pointwise domination, all reads, all windows
        for Y in reads:
            k0 = sum(1 for i in range(L) if Y[i] != 'A')
            ph = phi(k0)
            for w in Tg:
                kw = sum(1 for i in range(L) if Y[i] != w[i])
                check(f(kw) >= ph, "domination L=%d" % L, "G")
                check(-2 <= kw - k0 <= 2, "shift range L=%d" % L, "G")
        # exact mixture moments against the closed form
        E1 = Fraction(0)
        E2 = Fraction(0)
        for v in WS:
            for Y in reads:
                kk = sum(1 for i in range(L) if Y[i] != v[i])
                pr = Fraction(19, 20) ** (L - kk) * Fraction(1, 60) ** kk
                ph = phi(sum(1 for i in range(L) if Y[i] != 'A'))
                E1 += pr * ph
                E2 += pr * ph * ph
        E1 /= len(WS)
        E2 /= len(WS)
        G, G2, al = per_read_moments(L, K)
        cE1, cV = phi_moments(L, K, al)
        check(E1 == cE1, "mixture mean L=%d" % L, "G")
        check(E2 - E1 * E1 == cV, "mixture variance L=%d" % L, "G")
        # orthant containment at n = 1 with the exact atom quantiles
        law_g = {}
        law_S = {}
        for Y in reads:
            vec = tuple(f(sum(1 for i in range(L) if Y[i] != w[i])) for w in Tg)
            for v in Wg:
                kk = sum(1 for i in range(L) if Y[i] != v[i])
                pr = Fraction(19, 20) ** (L - kk) * Fraction(1, 60) ** kk / len(Wg)
                law_g[vec] = law_g.get(vec, Fraction(0)) + pr
            for v in WS:
                kk = sum(1 for i in range(L) if Y[i] != v[i])
                pr = Fraction(19, 20) ** (L - kk) * Fraction(1, 60) ** kk / len(WS)
                law_S[vec] = law_S.get(vec, Fraction(0)) + pr
        ells = []
        for j in range(len(Tg)):
            atoms = sorted({vec[j] for vec in law_g})
            best = None
            for a in atoms:
                tail = sum(pr for vec, pr in law_g.items() if vec[j] >= a)
                if tail >= Fraction(7, 8):
                    best = a if best is None or a > best else best
            check(best is not None, "atom quantile exists", "G")
            ells.append(best)
        c = max(ells)
        mass_phi = sum(pr for vec, pr in law_S.items() if min(vec) >= c)
        mass_orth = sum(pr for vec, pr in law_S.items() if all(vec[j] >= ells[j] for j in range(len(Tg))))
        check(mass_phi <= mass_orth, "orthant contains the phi event L=%d" % L, "G")


def block_H(W, eta):
    L = L_MAIN
    K, h, m, n = pair(L)
    alpha = Fraction(59, 56) ** L
    # m1: phi over |d| <= 1 fails the pointwise domination at L = 4
    Ls = 4
    Ks = Ls // 25
    alphas = Fraction(59, 56) ** Ls
    def fs(k):
        return Fraction(0) if k <= Ks else alphas * Fraction((-1) ** k, 59 ** k)
    found = False
    for r in itertools.product('ACGT', repeat=Ls):
        Y = ''.join(r)
        k0 = sum(1 for i in range(Ls) if Y[i] != 'A')
        ph1 = min(fs(k0 + d) for d in (-1, 0, 1))
        g = 'A' * (Ls + 12) + 'C' + 'A' * (Ls - 2) + 'C'
        ws = sorted({''.join(g[(i + j) % len(g)] for j in range(Ls)) for i in range(len(g))})
        for w in ws:
            kw = sum(1 for i in range(Ls) if Y[i] != w[i])
            if fs(kw) < ph1:
                found = True
                break
        if found:
            break
    check(found, "mutation m1 (|d|<=1) is detected", "H")
    # m2: sign flip in f fails the domination
    def fsig(k):
        return Fraction(0) if k <= Ks else -alphas * Fraction((-1) ** k, 59 ** k)
    found = False
    for r in itertools.product('ACGT', repeat=Ls):
        Y = ''.join(r)
        k0 = sum(1 for i in range(Ls) if Y[i] != 'A')
        ph = min(fs(k0 + d) for d in range(-2, 3))
        g = 'A' * (Ls + 12) + 'C' + 'A' * (Ls - 2) + 'C'
        ws = sorted({''.join(g[(i + j) % len(g)] for j in range(Ls)) for i in range(len(g))})
        for w in ws:
            kw = sum(1 for i in range(Ls) if Y[i] != w[i])
            if fsig(kw) < ph:
                found = True
                break
        if found:
            break
    check(found, "mutation m2 (sign) is detected", "H")
    # m3: dropping sqrt(n) makes the obstruction pin fail
    E1, V = phi_moments(L, K, alpha)
    c = W['B_g'][0] - Fraction(11, 10) * sqrt_bracket(W['B_g'][1])[0] / isqrt(n)
    z2_mut = (c - E1) ** 2 / V
    check(not (z2_mut > 10 ** 12), "mutation m3 (no sqrt n) is detected", "H")
    # m4: using alpha instead of eta in eps breaks the quantile strictness
    eps_mut = Fraction(3) * alpha / (sqrt_bracket(W['B_g'][1])[0] * isqrt(n))
    check(not (Phi_hi(Fraction(11, 10)) + eps_mut < Fraction(7, 8)),
          "mutation m4 (alpha for eta) is detected", "H")
    # m5: a wrong middle S-profile changes E[phi] out of its pin
    pm = phi_moments(L, K, alpha)[0]
    G, G2, _ = per_read_moments(L, K)
    mu_mut = (Fraction(6, h) * G[0] + Fraction(L - 1, h) * G[1] + Fraction(1, h) * G[2])
    check(not (Fraction('-1.258910') / 10 ** 11 * eta <= mu_mut
               <= Fraction('-1.258900') / 10 ** 11 * eta),
          "mutation m5 (profile) is detected", "H")
    # m6: one middle window only does not exceed 7/8
    Dlo, Dhi = D_bounds(Fraction(217261, 100000))
    Phi_lo_mid = Fraction(1, 2) - INV_SQRT_2PI_HI * Dhi
    check(not (1 * Phi_lo_mid > Fraction(7, 8)), "mutation m6 (one window) is detected", "H")
    # m7: a reversed bracket pin is detected
    mu, var = W['B_S']
    check(not (mu <= Fraction('-1.508600') / 10 ** 12 * eta),
          "mutation m7 (bracket direction) is detected", "H")


def block_I(W, eta):
    """Theorem 2: every pointwise statistic |psi| <= eta is obstructed at L = 20000."""
    L = L_MAIN
    K, h, m, n = pair(L)
    sdg = sqrt_bracket(W['B_g'][1])[0]
    U_B = W['B_g'][0] - Fraction(11, 10) * sdg / isqrt(n)
    a_lo = U_B - W['AL_S'][0]     # <= c - E[psi] for every pointwise psi
    check(a_lo > 0, "a_lo positive", "I")
    b_lo = sqrt_bracket(W['AL_S'][1])[0]
    b_hi = sqrt_bracket(W['AL_S'][1])[1]   # >= sd(F_{A^L}) >= per-read sd(psi) part
    s2 = 2 * eta                          # xi^2 <= 2 eta xi pointwise
    # w = sqrt(b^2 + s2 a): lower bracket from b_lo, upper from b_hi
    # (repair R-O7OR-6: with b_hi in the lower bracket w_lo could exceed w)
    w_lo = sqrt_bracket(b_lo * b_lo + s2 * a_lo)[0]
    w_hi = sqrt_bracket(b_hi * b_hi + s2 * a_lo)[1]
    check(w_lo >= b_hi, "w >= b", "I")
    check(w_lo <= sqrt_bracket(W['AL_S'][1] + s2 * a_lo)[0], "w_lo <= w", "I")
    lhs = a_lo * s2 + (w_lo - b_hi) ** 2
    tau = Fraction(10 ** 4, isqrt(n))
    rhs = tau * s2 * w_hi
    if '--report' in sys.argv:
        print("REPORT a_lo/eta=%s b_hi/eta=%s w/eta=%s" % (
            bracket(a_lo / eta), bracket(b_hi / eta), bracket(w_hi / eta)))
        print("REPORT lhs/eta^2=%s rhs/eta^2=%s ratio=%s" % (
            bracket(lhs / eta ** 2), bracket(rhs / eta ** 2), bracket(lhs / rhs)))
    check(lhs > rhs, "pointwise obstruction: h_min > 10^4/sqrt(n)", "I")
    check(lhs > 10 * rhs, "pointwise obstruction with a factor 10", "I")


# --------------------------------------------------------------------- main

def main():
    print("verify_506_x10_o7_orthant: start")
    eta = block_A()
    block_B()
    G, G2, _ = per_read_moments(L_MAIN, 800)
    W = block_C(G, G2, eta)
    block_D(W, eta)
    block_E(W, eta)
    block_F()
    block_G()
    block_H(W, eta)
    block_I(W, eta)
    expected = {'?': 428, 'A': 17, 'B': 136, 'C': 28, 'D': 12, 'E': 6, 'F': 53,
                'G': 3729, 'H': 7, 'I': 5}
    print("blocks:", " ".join("%s=%d" % (b, BLOCKS[b]) for b in sorted(BLOCKS)), "total", CHECKS)
    check(sum(expected.values()) == CHECKS, "total count", "counts")
    for b, cnt in expected.items():
        check(BLOCKS.get(b, 0) == cnt, "block count [%s] = %d" % (b, cnt), "counts")
    print("verify_506_x10_o7_orthant: OK (%d exact checks)" % CHECKS)
    return 0


if __name__ == '__main__':
    sys.exit(main())
