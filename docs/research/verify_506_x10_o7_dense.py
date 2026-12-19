#!/usr/bin/env python3
"""Exact verifier for the dense-regime run of the O7 Berry-Esseen/Chernoff
certificate at the two-run pair (packet o7dense, #506 milestone 2).

Setting
-------
The two-run pair of docs/research/x10-o7-qpair-506.md:
S_L = A^{L+5}C (length h = L+6) and g_L = A^{L+12} C A^{L-2} C
(length m = 2L+12 = 2h), with K_L = floor(L/25),
eta_L = (59/56)^L 59^{-(K_L+1)}, B_L = 2L+12, n_L = 4 B_L^4 (B_L+3)
(C0 = 1) and P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d / (20^{L-d} 60^d).

The exact per-read moments (docs/research/x10-o7-mw-506.md Lemmas 4.1-4.2,
repaired R-O7MW-4)

    G_d  = E[F_w | d_H(v,w)=d]
         = (59/56)^L   ( E_full[(-1/59)^k] - sum_{k<=K} (-1/59)^k P_d(k) )
    G2_d = E[F_w^2 | d_H(v,w)=d]
         = (59/56)^{2L} ( E_full[59^{-2k}] - sum_{k<=K} 59^{-2k} P_d(k) )

are computed here by a memory-efficient exact scheme: the coefficients
c_k(d) = [z^k](19+z)^{L-d}(1+59z)^d are generated one at a time by the exact
three-term recurrence of the differential identity

    P'(z)(19+z)(1+59z) = P(z)[(L-d)(1+59z) + 59 d (19+z)] ,

i.e., with a = L-d, b = d,

    c_{k+1} = [ (a + 1121 b - 1122 k) c_k + 59 (a + b - k + 1) c_{k-1} ]
              / (19 (k+1)) ,

where the division is exact, and the weighted sums

    S1 = sum_{k<=K} (-1)^k 59^{K-k} c_k ,  S2 = sum_{k<=K} 59^{2(K-k)} c_k

are accumulated on the fly.  Only c_{k-1}, c_k, S1, S2 are retained, so the
peak memory is O(L) bits instead of O(L^2) for the full pmf.  There is no
truncation error: the tail k > K is handled by the exact closed forms
E_full[(-1/59)^k] and E_full[59^{-2k}], and only k <= K enters the sums.

The certificate is that of docs/research/x10-o7-be-506.md (repaired
R-O7BE-1): with z = 6/5, d = mu_g - z sigma_g/sqrt(n) - mu_S, f = eta_L,
y = d f/(e2_S + d f) and E = n d^2 (1-y)/(2 e2_S), a window w certifies if

    d > 0,  E >= 21/10,  Phi_lower(6/5) - 2 f/(sigma_g sqrt(n)) >= 7/8 .

Blocks
------
[A] the recurrence against the direct coefficient formula (every k <= K,
    every d <= min(3,L), L = 2..40), the normalisation and the exact mean of
    P_d, and the closed forms A2 = 3307/3481, B2 = 1/59;
[B] G_d, G2_d from the scheme against a full-pmf summation (L = 2..60);
[C] the full sweep L = 4..600 of the certificate (Fraction route): exactly
    L = 465 fails, and the be note's Table 1 rows are reproduced exactly
    (window and the three pins shift >= shift_lb, E >= E_lb, eps <= eps_ub);
[D] the L = 5000 pins of the be note: at w_0, shift >= 47261/50,
    E >= 445558, eps <= 109/10^10;
[E] the dense run at the L of the note's dense table, by the integer route
    (no Fraction reductions on huge numbers): at every window type d <= 0
    and eps > Phi_lower(6/5) - 7/8 (the certificate fails), with the pinned
    exact decimal floors of the shift and of eps;
[F] the m0 certificate (docs/research/x10-o7-m0-506.md Theorem M0-6,
    repaired R-O7M0-4) at the same dense L, and the atom ratio
    P_d(K+1)/P_0(K+1) = R_d/3^d against the audited closed form (m0 Lemma
    M0-5), an independent check of the recurrence at k = K+1;
[G] real mutations, each killed by a named check;
[H] the integer route of [E] against the Fraction certificate at
    L = 600, 1000 (every window: equal floors and decisions).

The default run checks the dense L 40000, 42000, 44000, 46000; --long adds
41000, 43000, 45000 and a second (Fraction) route over the sweep of [C].
Exact arithmetic only: integers and Fractions; no randomness, no floating
point in any decision, no substring tests.
"""
import sys
from math import comb, isqrt
from fractions import Fraction as Fr

CHECKS = 0


def check(cond, what):
    global CHECKS
    if not cond:
        raise SystemExit("FAIL: " + what)
    CHECKS += 1


# ---------------------------------------------------------------- basics ---

def K_of(L):
    return L // 25


def n_of(L, B_factor=4):
    B = 2 * L + 12
    return B_factor * B ** 4 * (B + 3)


def profiles(L, name):
    """Clean-window counts by Hamming distance (anti7 Lemma 2.1, repaired)."""
    if name == "AL":
        return (13, 2 * L - 2, 1), (6, L)
    if name == "w0":
        return (1, 14, 2 * L - 3), (1, 6, L - 1)
    if name == "w1":
        return (2, 13, 2 * L - 4, 1), (1, 6, L - 1)
    if name == "B":
        return (1, 2, 13, 2 * L - 4), (0, 2, 6, L - 2)
    raise ValueError(name)


WINDOWS = ("w1", "B", "w0", "AL")


# ---------------------------------------------------- truncated recurrence ---

def iter_coeffs(L, d, b_coef=1121):
    """Yield c_k = [z^k](19+z)^(L-d)(1+59z)^d for k = 0, 1, ... (exact).

    The constant 1121 is 19*59; together with 1122 = 19 + 59 it comes from
    P'(z)(19+z)(1+59z) = P(z)[(L-d)(1+59z) + 59 d (19+z)] (see the header).
    b_coef is a mutation hook used only by block [G].
    """
    a, b = L - d, d
    c_prev, c = 0, 19 ** a          # c_{-1} = 0, c_0 = 19^a
    k = 0
    while True:
        yield c
        num = (a + b_coef * b - 1122 * k) * c + 59 * (a + b - k + 1) * c_prev
        den = 19 * (k + 1)
        q, r = divmod(num, den)
        if r:
            raise AssertionError(
                "non-exact recurrence division at L=%d d=%d k=%d" % (L, d, k))
        c_prev, c = c, q
        k += 1


def coeff_sums(L, d, K):
    """(S1, S2, c_K) for the coefficients up to index K."""
    S1 = S2 = 0
    cK = None
    gen = iter_coeffs(L, d)
    for k in range(K + 1):
        c = next(gen)
        S1 = 59 * S1 + (-c if k & 1 else c)
        S2 = 3481 * S2 + c
        cK = c
    return S1, S2, cK


def coeff_at(L, d, j):
    gen = iter_coeffs(L, d)
    for _ in range(j + 1):
        c = next(gen)
    return c


def direct_coeff(L, d, k):
    """The coefficient by the direct binomial formula (small L only)."""
    return sum(comb(L - d, i) * 19 ** (L - d - i) * comb(d, k - i) * 59 ** (k - i)
               for i in range(max(0, k - d), min(k, L - d) + 1))


# ------------------------------------- common-denominator exact moments ---

def moments_common(L):
    """Integers Q, Q2, P[0..3], P2[0..3] with G_d = P[d]/Q, G2_d = P2[d]/Q2."""
    K = K_of(L)
    Q = 56 ** L * 20 ** L * 60 ** 3
    Q2 = 56 ** (2 * L) * 20 ** L * 60 ** 3
    P = [0, 0, 0, 0]
    P2 = [0, 0, 0, 0]
    for d in range(4):
        if d > L:
            continue
        S1, S2, _ = coeff_sums(L, d, K)
        # G_d = 1 - 59^(L-K) S1 / (56^L 20^L)  (d = 0),
        # G_d = - 59^(L-K) S1 / (56^L 20^(L-d) 60^d)  (d >= 1)
        num1 = 59 ** (L - K) * S1 * 20 ** d * 60 ** (3 - d)
        P[d] = (56 ** L * 20 ** L * 60 ** 3 - num1) if d == 0 else -num1
        # G2_d = 59^d 3307^(L-d)/56^(2L)
        #        - 59^(2L-2K) S2 / (56^(2L) 20^(L-d) 60^d)
        P2[d] = (59 ** d * 3307 ** (L - d) * 20 ** L * 60 ** 3
                 - 59 ** (2 * L - 2 * K) * S2 * 20 ** d * 60 ** (3 - d))
    return Q, Q2, P, P2


def window_ints(L, name, Q, Q2, P, P2):
    """Unreduced integer data of one window.

    var_g = vgn/vgd, var_S = vsn/vsd, mu_g - mu_S = X/(m h Q),
    mu_S = Ns/(h Q), e2_S = N2s/(h Q2).
    """
    cg, cs = profiles(L, name)
    size = max(len(cg), len(cs))
    cg = tuple(cg) + (0,) * (size - len(cg))
    cs = tuple(cs) + (0,) * (size - len(cs))
    m, h = 2 * L + 12, L + 6
    Ng = sum(cg[d] * P[d] for d in range(size))
    Ns = sum(cs[d] * P[d] for d in range(size))
    N2g = sum(cg[d] * P2[d] for d in range(size))
    N2s = sum(cs[d] * P2[d] for d in range(size))
    return {"Ng": Ng, "Ns": Ns, "N2g": N2g, "N2s": N2s, "m": m, "h": h,
            "Q": Q, "Q2": Q2,
            "vgn": N2g * m * Q * Q - Ng * Ng * Q2, "vgd": m * m * Q * Q * Q2,
            "vsn": N2s * h * Q * Q - Ns * Ns * Q2, "vsd": h * h * Q * Q * Q2,
            "X": Ng * h - Ns * m}


def window_data(L, name, Q, Q2, P, P2):
    """Exact per-window data as Fractions (used on the small range)."""
    wi = window_ints(L, name, Q, Q2, P, P2)
    mu_g = Fr(wi["Ng"], wi["m"] * Q)
    mu_S = Fr(wi["Ns"], wi["h"] * Q)
    return {"mu_g": mu_g, "mu_S": mu_S,
            "e2_S": Fr(wi["N2s"], wi["h"] * Q2),
            "var_g": Fr(wi["vgn"], wi["vgd"]),
            "var_S": Fr(wi["vsn"], wi["vsd"]),
            "Ng": wi["Ng"], "Ns": wi["Ns"], "m": wi["m"], "h": wi["h"],
            "Q": Q}


# ------------------------------------------------------ square brackets ---

def sqrt_lower_parts(p, q, bits=64):
    """(num, den) with sqrt(p/q) >= num/den (p, q > 0)."""
    return isqrt(p * q * 10 ** (2 * bits)), q * 10 ** bits


def sqrt_upper_parts(p, q, bits=64):
    """(num, den) with sqrt(p/q) <= num/den (p, q > 0)."""
    return isqrt(p * q * 10 ** (2 * bits)) + 1, q * 10 ** bits


def sqrt_lower(v, bits=64):
    if v == 0:
        return Fr(0)
    return Fr(*sqrt_lower_parts(v.numerator, v.denominator, bits))


def sqrt_upper(v, bits=64):
    if v == 0:
        return Fr(0)
    return Fr(*sqrt_upper_parts(v.numerator, v.denominator, bits))


def phi_lower(z):
    return Fr(1, 2) + Fr(100, 251) * (z - z ** 3 / 6 + z ** 5 / 40 - z ** 7 / 336)


def margin():
    """Phi_lower(6/5) - 7/8 (a positive rational)."""
    return phi_lower(Fr(6, 5)) - Fr(7, 8)


def floor_dec(x, digits=6):
    """floor(x * 10^digits) as an integer (exact, for any sign)."""
    scaled = x * 10 ** digits
    return scaled.numerator // scaled.denominator


# ------------------------------------------- certificate (Fraction route) ---

def certificate(L, name, Q, Q2, P, P2, *, z=Fr(6, 5), k_off=0, n_factor=4):
    """The repaired be certificate at one window (R-O7BE-1), exact."""
    wd = window_data(L, name, Q, Q2, P, P2)
    K = K_of(L) + k_off
    n = n_of(L, n_factor)
    sqn = isqrt(n)
    f = Fr(59, 56) ** L / 59 ** (K + 1)
    mu_g, mu_S, e2_S, var_g = wd["mu_g"], wd["mu_S"], wd["e2_S"], wd["var_g"]
    out = dict(wd)
    out.update({"f": f, "n": n, "K": K,
                "shift": Fr(sqn) * (mu_g - mu_S) / sqrt_upper(wd["var_S"]),
                "eps": 2 * f / (sqrt_lower(var_g) * sqn)})
    d = mu_g - z * sqrt_upper(var_g) / sqn - mu_S
    out["d"] = d
    out["phi_ok"] = phi_lower(z) - out["eps"] >= Fr(7, 8)
    out["E"] = None
    out["certified"] = False
    if d > 0:
        y = d * f / (e2_S + d * f)
        out["y"] = y
        if y < 1:
            E = n * d * d * (1 - y) / (2 * e2_S)
            out["E"] = E
            out["certified"] = out["phi_ok"] and E >= Fr(21, 10)
    return out


# ------------------------------------------ certificate (integer route) ---

def certificate_ints(L, name, Q, Q2, P, P2, *, z=Fr(6, 5)):
    """The same certificate and pins, entirely in unreduced integers.

    Returns (d_pos_sqrt, d_pos_exact, eps_gt, eps_gt_exact, shift_floor6,
    eps_floor6): the certificate's d and eps decisions in bracket form and
    with the exact square root, plus the two floor pins.
    """
    wi = window_ints(L, name, Q, Q2, P, P2)
    vgn, vgd, vsn, vsd = wi["vgn"], wi["vgd"], wi["vsn"], wi["vsd"]
    m, h, Q = wi["m"], wi["h"], wi["Q"]
    X = wi["X"]
    n = n_of(L)
    sqn = isqrt(n)
    K = K_of(L)
    fn, fd = 59 ** (L - K - 1), 56 ** L
    zn, zd = z.numerator, z.denominator

    # d > 0 with sqrt_upper(var_g): X sqn gu_d zd > z gu_n m h Q (needs X > 0)
    gu_n, gu_d = sqrt_upper_parts(vgn, vgd)
    d_pos_sqrt = X > 0 and X * sqn * gu_d * zd > zn * gu_n * m * h * Q
    # d > 0 with the exact sqrt: X^2 sqn^2 zd^2 vgd > zn^2 vgn (m h Q)^2
    d_pos_exact = X > 0 and X * X * sqn * sqn * zd * zd * vgd > zn * zn * vgn * (m * h * Q) ** 2

    # eps = 2 fn gl_d / (fd gl_n sqn) with sqrt_lower(var_g) = gl_n/gl_d is the
    # certificate's error term; eps > margin  <=>  eps_n md > mn eps_d exactly.
    gl_n, gl_d = sqrt_lower_parts(vgn, vgd)
    eps_n = 2 * fn * gl_d
    eps_d = fd * gl_n * sqn
    mn, md = margin().numerator, margin().denominator
    eps_gt = eps_n * md > mn * eps_d
    # the same with the exact sqrt(var_g): 4 fn^2 md^2 vgd > mn^2 vgn sqn^2 fd^2
    eps_gt_exact = 4 * fn * fn * md * md * vgd > mn * mn * vgn * sqn * sqn * fd * fd

    # shift = sqn X su_d / (m h Q su_n) with sqrt_upper(var_S) = su_n/su_d
    su_n, su_d = sqrt_upper_parts(vsn, vsd)
    shift_n = sqn * X * su_d
    shift_d = m * h * Q * su_n
    shift_floor6 = (shift_n * 10 ** 6) // shift_d
    eps_floor6 = (eps_n * 10 ** 6) // eps_d
    return (d_pos_sqrt, d_pos_exact, eps_gt, eps_gt_exact,
            shift_floor6, eps_floor6)


# --------------------------------------------------------------- blocks ---

def block_A():
    for L in range(2, 41):
        K = K_of(L)
        for d in range(min(3, L) + 1):
            gen = iter_coeffs(L, d)
            for k in range(K + 1):
                check(next(gen) == direct_coeff(L, d, k),
                      "[A] recurrence coefficient L=%d d=%d k=%d" % (L, d, k))
            den = 20 ** (L - d) * 60 ** d
            total = sum(Fr(direct_coeff(L, d, k), den) for k in range(L + 1))
            check(total == 1, "[A] P_d normalised L=%d d=%d" % (L, d))
            mean = sum(Fr(k * direct_coeff(L, d, k), den) for k in range(L + 1))
            check(mean == Fr(L - d, 20) + Fr(59 * d, 60),
                  "[A] P_d mean L=%d d=%d" % (L, d))
    check(Fr(3307, 3481) == Fr(19, 20) + Fr(1, 20) / 59 ** 2,
          "[A] A2 = 3307/3481")
    check(Fr(1, 59) == Fr(1, 60) + Fr(59, 60) / 59 ** 2, "[A] B2 = 1/59")


def block_B():
    for L in range(2, 61):
        K = K_of(L)
        Q, Q2, P, P2 = moments_common(L)
        for d in range(min(3, L) + 1):
            den = 20 ** (L - d) * 60 ** d
            pmf = [Fr(direct_coeff(L, d, k), den) for k in range(L + 1)]
            near1 = sum(Fr(-1, 59) ** k * pmf[k] for k in range(K + 1))
            near2 = sum(Fr(1, 59) ** (2 * k) * pmf[k] for k in range(K + 1))
            full1 = Fr(56, 59) ** L if d == 0 else Fr(0)
            full2 = Fr(3307, 3481) ** (L - d) * Fr(1, 59) ** d
            G = Fr(59, 56) ** L * (full1 - near1)
            G2 = Fr(59, 56) ** (2 * L) * (full2 - near2)
            check(Fr(P[d], Q) == G, "[B] G_d L=%d d=%d" % (L, d))
            check(Fr(P2[d], Q2) == G2, "[B] G2_d L=%d d=%d" % (L, d))


TABLE1 = """398 w1 13431/50 3436341/100 135891/500000000000
420 B 79/10 437/20 55831/200000000000
421 w0 723/100 1749/100 119823/500000000000
443 w1 5211/20 1618429/50 53139/250000000000
487 w1 4907/20 717832/25 21289/125000000000
509 B 33/5 1421/100 17579/100000000000
510 w0 361/50 1751/100 76949/500000000000
531 w1 23431/100 2620053/100 139317/1000000000000
532 w1 24573/100 721126/25 69761/500000000000
553 B 431/50 1339/50 143999/1000000000000
554 w0 5 697/100 31759/250000000000
575 w1 22657/100 2451377/100 115943/1000000000000
576 w1 5943/25 2701133/100 116121/1000000000000"""


def parse_table1():
    rows = []
    for line in TABLE1.splitlines():
        parts = line.split()
        check(len(parts) == 5, "[C] table row arity %r" % (line,))
        L = int(parts[0])
        name = parts[1]
        check(name in WINDOWS, "[C] table window %r" % (name,))
        rows.append((L, name) + tuple(Fr(p) for p in parts[2:]))
    return rows


def sweep_row(L):
    """(name, certificate) of the first certified window in WINDOWS order."""
    Q, Q2, P, P2 = moments_common(L)
    for name in WINDOWS:
        c = certificate(L, name, Q, Q2, P, P2)
        if c["certified"]:
            return name, c
    return None, None


def block_C():
    bad = []
    for L in range(4, 601):
        name, _ = sweep_row(L)
        if name is None:
            bad.append(L)
    check(bad == [465],
          "[C] the sweep's uncertified set is exactly {465}: %d values" % len(bad))
    rows = parse_table1()
    check([r[0] for r in rows] ==
          [398, 420, 421, 443, 487, 509, 510, 531, 532, 553, 554, 575, 576],
          "[C] table L tuple")
    for L, name, shift_lb, E_lb, eps_ub in rows:
        got_name, c = sweep_row(L)
        check(got_name == name,
              "[C] table window at L=%d: %r vs %r" % (L, got_name, name))
        check(c["d"] > 0, "[C] table d > 0 at L=%d" % L)
        check(c["shift"] >= shift_lb, "[C] table shift at L=%d" % L)
        check(c["E"] is not None and c["E"] >= E_lb, "[C] table E at L=%d" % L)
        check(c["eps"] <= eps_ub, "[C] table eps at L=%d" % L)


def block_D():
    L = 5000
    Q, Q2, P, P2 = moments_common(L)
    c = certificate(L, "w0", Q, Q2, P, P2)
    check(c["certified"], "[D] L=5000 w0 certifies")
    check(c["shift"] >= Fr(47261, 50), "[D] L=5000 shift >= 47261/50")
    check(c["E"] is not None and c["E"] >= Fr(445558), "[D] L=5000 E >= 445558")
    check(c["eps"] <= Fr(109, 10 ** 10), "[D] L=5000 eps <= 109/10^10")


# The dense run pins: L -> {window: (floor6(shift), floor6(eps))}.
# Every value is an exact floor of an exact rational, recomputed in block [E].
DENSE = {
    40000: {"w1": (-32, 37058), "B": (-44, 41352),
            "w0": (38, 37058), "AL": (-35, 33219)},
    41000: {"w1": (-19, 61577), "B": (-26, 68712),
            "w0": (22, 61577), "AL": (-21, 55198)},
    42000: {"w1": (-11, 102456), "B": (-15, 114328),
            "w0": (13, 102456), "AL": (-13, 91843)},
    43000: {"w1": (-7, 170691), "B": (-9, 190468),
            "w0": (7, 170691), "AL": (-8, 153009)},
    44000: {"w1": (-4, 284716), "B": (-6, 317702),
            "w0": (4, 284716), "AL": (-5, 255222)},
    45000: {"w1": (-3, 475464), "B": (-4, 530546),
            "w0": (2, 475464), "AL": (-3, 426209)},
    46000: {"w1": (-2, 794886), "B": (-2, 886969),
            "w0": (1, 794887), "AL": (-2, 712541)},
}
DENSE_L = (40000, 41000, 42000, 43000, 44000, 45000, 46000)
# the default run checks these four; --long checks all seven
DENSE_DEFAULT = (40000, 42000, 44000, 46000)


def block_E(checked_L=DENSE_DEFAULT):
    check(tuple(sorted(DENSE)) == DENSE_L, "[E] dense pin set")
    check(checked_L and all(L in DENSE for L in checked_L),
          "[E] dense checked set")
    for L in checked_L:
        Q, Q2, P, P2 = moments_common(L)
        for name in WINDOWS:
            (d_pos_sqrt, d_pos_exact, eps_gt, eps_gt_exact,
             shift_floor6, eps_floor6) = certificate_ints(L, name, Q, Q2, P, P2)
            check(d_pos_sqrt == d_pos_exact,
                  "[E] d decision: sqrt form = exact form L=%d %s" % (L, name))
            check(eps_gt == eps_gt_exact,
                  "[E] eps decision: isqrt form = exact form L=%d %s" % (L, name))
            check(not d_pos_exact, "[E] d <= 0 at L=%d %s" % (L, name))
            check(eps_gt, "[E] eps > margin at L=%d %s" % (L, name))
            pin = DENSE[L][name]
            check(shift_floor6 == pin[0],
                  "[E] shift floor6 at L=%d %s: %d vs %d"
                  % (L, name, shift_floor6, pin[0]))
            check(eps_floor6 == pin[1],
                  "[E] eps floor6 at L=%d %s: %d vs %d"
                  % (L, name, eps_floor6, pin[1]))


def R_d(L, d, j):
    """The audited atom ratio R_d of m0 Lemma M0-5 (Gatom_d = R_d/3^d)."""
    if d == 0:
        return Fr(1)
    if d == 1:
        return (Fr(L - j, 19) + 59 * j) / L
    if d == 2:
        return (Fr((L - j) * (L - j - 1), 361) + Fr(2 * 59 * j * (L - j), 19)
                + 59 * 59 * j * (j - 1)) / (L * (L - 1))
    raise ValueError(d)


def Gatom(L, d, j):
    """P_d(j)/P_0(j) exactly, from the recurrence's c_j values."""
    return Fr(coeff_at(L, d, j) * 20 ** d, coeff_at(L, 0, j) * 60 ** d)


def m0_certificate(L):
    """The repaired m0 inequalities (R-O7M0-4) on the 1/1000 grid of s.

    The first inequality 333 s^2 n T Gmin >= 212 is increasing in s and the
    second is decreasing, so the best grid point is the smallest s with the
    first; the certificate holds iff the second holds there.
    """
    j = K_of(L) + 1
    T = Fr(comb(L, j) * 19 ** (L - j), 20 ** L)
    c = {d: coeff_at(L, d, j) for d in range(3)}
    Gmin = min(Fr(c[d] * 20 ** d, c[0] * 60 ** d) for d in range(3))
    n = n_of(L)
    mu = Fr(103, 100) * n * T
    lo, hi = 1, 499
    if 333 * Fr(hi, 1000) ** 2 * n * T * Gmin < 212:
        return None, T, Gmin
    while lo < hi:
        mid = (lo + hi) // 2
        if 333 * Fr(mid, 1000) ** 2 * n * T * Gmin >= 212:
            hi = mid
        else:
            lo = mid + 1
    s = Fr(lo, 1000)
    if (1 + Fr(120, L) * mu) * (Fr(102, 100) * s + Fr(1, 1000)) < Fr(3, 8):
        return s, T, Gmin
    return None, T, Gmin


def block_F(checked_L=DENSE_DEFAULT):
    for L in checked_L:
        s, T, Gmin = m0_certificate(L)
        check(s is not None, "[F] m0 certificate at L=%d" % L)
        j = K_of(L) + 1
        for d in range(3):
            check(Gatom(L, d, j) == R_d(L, d, j) / 3 ** d,
                  "[F] atom ratio R_d/3^d at L=%d d=%d" % (L, d))


def block_G():
    # (1) the recurrence coefficient 1121 -> 1120 changes the coefficients
    L, d = 30, 2
    gen = iter_coeffs(L, d)
    true_vals = [next(gen) for _ in range(6)]
    mut_gen = iter_coeffs(L, d, b_coef=1120)
    mut_vals = []
    try:
        for _ in range(6):
            mut_vals.append(next(mut_gen))
    except AssertionError:
        pass
    check(mut_vals != true_vals, "[G] mutation 1121->1120 changes the coefficients")
    # (2) the truncation K -> K-1 changes G2_1 at L = 40
    L = 40
    K = K_of(L)
    Q, Q2, P, P2 = moments_common(L)
    near2 = sum(Fr(1, 59) ** (2 * k) * Fr(direct_coeff(L, 1, k), 20 ** (L - 1) * 60)
                for k in range(K))
    full2 = Fr(3307, 3481) ** (L - 1) * Fr(1, 59)
    check(Fr(59, 56) ** (2 * L) * (full2 - near2) != Fr(P2[1], Q2),
          "[G] K-1 truncation changes G2_1 at L=40")
    # (3) z = 3/2 instead of 6/5 changes an exact d decision at L = 465
    Q, Q2, P, P2 = moments_common(465)
    true_set = [certificate_ints(465, nm, Q, Q2, P, P2)[1] for nm in WINDOWS]
    mut_set = [certificate_ints(465, nm, Q, Q2, P, P2, z=Fr(3, 2))[1]
               for nm in WINDOWS]
    check(true_set != mut_set, "[G] z=3/2 mutation changes the d decisions at L=465")
    # (4) a margin of 1/10 instead of Phi_lower(6/5)-7/8 flips the eps decision
    Q, Q2, P, P2 = moments_common(40000)
    wi = window_ints(40000, "AL", Q, Q2, P, P2)
    fn, fd = 59 ** (40000 - K_of(40000) - 1), 56 ** 40000
    gl_n, gl_d = sqrt_lower_parts(wi["vgn"], wi["vgd"])
    eps_n, eps_d = 2 * fn * gl_d, fd * gl_n * isqrt(n_of(40000))
    mn, md = margin().numerator, margin().denominator
    check(eps_n * md > mn * eps_d, "[G] eps > margin at L=40000 AL")
    check(not (10 * eps_n > eps_d),
          "[G] margin 1/10 mutation flips the eps decision at L=40000 AL")
    # (5) the atom ratio with denominator 20 instead of 60 is wrong
    j = 30
    c1, c0 = coeff_at(30, 1, j), coeff_at(30, 0, j)
    check(Fr(c1 * 20, c0 * 60) == Gatom(30, 1, j), "[G] atom ratio formula")
    check(Fr(c1 * 20, c0 * 20) != Gatom(30, 1, j), "[G] mutation 60->20 rejected")
    # (6) Q2 scaled by 59 breaks the G2 identity at L = 10, d = 0
    L = 10
    Q, Q2, P, P2 = moments_common(L)
    K = K_of(L)
    pmf = [Fr(direct_coeff(L, 0, k), 20 ** L) for k in range(L + 1)]
    near2 = sum(Fr(1, 59) ** (2 * k) * pmf[k] for k in range(K + 1))
    trueG2 = Fr(59, 56) ** (2 * L) * (Fr(3307, 3481) ** L - near2)
    check(Fr(P2[0], Q2) == trueG2 and Fr(P2[0], Q2 * 59) != trueG2,
          "[G] Q2 scale mutation rejected")


def block_H():
    # the integer route against the Fraction certificate (every window)
    for L in (600, 1000):
        Q, Q2, P, P2 = moments_common(L)
        for name in WINDOWS:
            c = certificate(L, name, Q, Q2, P, P2)
            (d_pos_sqrt, d_pos_exact, eps_gt, eps_gt_exact,
             shift_floor6, eps_floor6) = certificate_ints(L, name, Q, Q2, P, P2)
            check(d_pos_sqrt == (c["d"] > 0),
                  "[H] d decision at L=%d %s" % (L, name))
            check(d_pos_exact == (c["d"] > 0),
                  "[H] d decision (exact) at L=%d %s" % (L, name))
            check(eps_gt == (not c["phi_ok"]),
                  "[H] eps decision at L=%d %s" % (L, name))
            check(shift_floor6 == floor_dec(c["shift"]),
                  "[H] shift floor6 at L=%d %s" % (L, name))
            check(eps_floor6 == floor_dec(c["eps"]),
                  "[H] eps floor6 at L=%d %s" % (L, name))


def block_long():
    for L in range(4, 601):
        name, _ = sweep_row(L)
        Q, Q2, P, P2 = moments_common(L)
        certified = [nm for nm in WINDOWS
                     if certificate(L, nm, Q, Q2, P, P2)["certified"]]
        if L == 465:
            check(certified == [], "[C-long] 465 fails")
        else:
            check(certified and certified[0] == name,
                  "[C-long] first certified window at L=%d" % L)


def emit_dense(Ls):
    """Print the dense pins (exact floors) as a Python literal for DENSE."""
    print("DENSE = {")
    for L in Ls:
        Q, Q2, P, P2 = moments_common(L)
        print("    %d: {" % L)
        for name in WINDOWS:
            (d_pos_sqrt, d_pos_exact, eps_gt, eps_gt_exact,
             shift_floor6, eps_floor6) = certificate_ints(L, name, Q, Q2, P, P2)
            print('        "%s": (%d, %d),  # d>0=%s  eps>margin=%s'
                  % (name, shift_floor6, eps_floor6, d_pos_sqrt, eps_gt))
        print("    },")
    print("}")


def main():
    argv = sys.argv[1:]
    long = "--long" in argv
    if "--emit-dense" in argv:
        Ls = [int(v) for v in argv[argv.index("--emit-dense") + 1:] if v.isdigit()]
        emit_dense(Ls)
        return
    block_A()
    block_B()
    block_C()
    block_D()
    block_E(DENSE_L if long else DENSE_DEFAULT)
    block_F(DENSE_L if long else DENSE_DEFAULT)
    block_G()
    block_H()
    if long:
        block_long()
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
