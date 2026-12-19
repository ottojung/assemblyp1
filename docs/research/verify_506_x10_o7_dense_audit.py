#!/usr/bin/env python3
"""Independent audit verifier for the O7 dense note
(docs/research/x10-o7-dense-506.md, packet o7denseaudit, #506 milestone 2).

This verifier shares no code with the target verifier
(verify_506_x10_o7_dense.py) or with any other 506 verifier. It is written
from the definitions in the notes, and it uses a different route for the
per-read coefficients: the direct binomial expansion

    c_k = [z^k] (19+z)^(L-d) (1+59z)^d
        = sum_j binom(L-d,k-j) 19^(L-d-k+j) binom(d,j) 59^j,

not the target's three-term recurrence. The recurrence is only *tested*
against this route (block [A]).

Every decision in the dense and sweep blocks is made with unreduced
integers, in both one-sided directions of every square-root bracket, so a
negative decision (e.g. "the certificate fails") is as rigorous as a
positive one. The target's verifier uses only the certificate-favourable
direction (`isqrt(n)` for `sqrt(n)`, `sqrt_lower` for `eps`, `sqrt_upper`
for `d`), which makes its negative decisions one-sided; the audit checks
the opposite direction as well (review R-O7D-1).

Blocks
------
[A] the target's recurrence against the direct binomial route, every
    k <= K_L, d <= min(3,L), L = 2..40; exact divisibility; the
    normalisation and exact mean of P_d; A2 = 3307/3481, B2 = 1/59;
[B] the no-truncation identity: G_d, G2_d from the closed form
    alpha (E_full - sum_{k<=K}) equal the *full tail sum* over k > K of
    the complete pmf (no recurrence), L = 2..30, d <= 3; and Lemma 4.1's
    E_full values directly;
[C] the four window profiles by direct circular start counting, L = 4..10;
[D] the dense run at all seven L = 40000,...,46000: d <= 0 and
    eps > margin with both one-sided brackets (rigorous failure), the
    exact n-based decisions, the two floor pins two-sided, the note's
    Table 1, and the target's one-sided forms; plus a Fraction cross-check
    of the integer algebra at L = 600, 1000;
[E] the sweep L = 4..600: exactly 465 uncertified, rigorous failure at
    465, and the be Table 1 (parsed from x10-o7-be-506.md);
[F] L = 5000 at w_0: certificate and the be pins;
[G] the repaired m0 certificate (R-O7M0-4) at the dense L, from the m0
    note (brute force over the 1/1000 grid), and the R_d closed form;
[H] (--mutations) twelve mutations of the target verifier, run against
    selected target blocks, each reported killed or surviving.

Exact arithmetic only: integers and Fractions, no randomness, no
floating point in any decision. Standard library only.

    python3 docs/research/verify_506_x10_o7_dense_audit.py
    python3 docs/research/verify_506_x10_o7_dense_audit.py --long
    python3 docs/research/verify_506_x10_o7_dense_audit.py --only D,E
    python3 docs/research/verify_506_x10_o7_dense_audit.py --mutations
"""
import sys
import time
from fractions import Fraction as Fr
from math import comb, isqrt

CHECKS = 0


def ck(cond, what):
    global CHECKS
    if not cond:
        raise SystemExit("FAIL: " + what)
    CHECKS += 1


# ------------------------------------------------------------- pair data ---

def K_of(L):
    return L // 25


def B_of(L):
    return 2 * L + 12


def n_of(L):
    B = B_of(L)
    return 4 * B ** 4 * (B + 3)


def eta_parts(L):
    K = K_of(L)
    return 59 ** (L - K - 1), 56 ** L


def profiles(L, name):
    """(g tuple, S tuple) of window counts at d = 0,1,2,3."""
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


# --------------------------------------- independent coefficient route ---

def coeffs_direct(L, d, K):
    """c_0..c_K by the binomial expansion (no recurrence).

    c_k = sum_{j<=d} binom(L-d,k-j) 19^(L-d-k+j) binom(d,j) 59^j, so with
    ca[t] = binom(L-d,t) and q19[t] = 19^(L-d-t) (both built incrementally)
    each c_k is a sum of at most d+1 products.
    """
    a = L - d
    top = min(K, a)
    ca = [1]
    for t in range(1, top + 1):
        ca.append(ca[-1] * (a - t + 1) // t)
    q19 = [19 ** a]
    for t in range(1, top + 1):
        q19.append(q19[-1] // 19)
    cd = [comb(d, j) for j in range(d + 1)]
    p59 = [1]
    for _ in range(d):
        p59.append(p59[-1] * 59)
    out = []
    for k in range(K + 1):
        s = 0
        for j in range(min(d, k) + 1):
            t = k - j
            if t > a:
                continue
            s += ca[t] * q19[t] * cd[j] * p59[j]
        out.append(s)
    return out


def coeffs_rec(L, d, K, b_coef=1121):
    """The target's claimed recurrence, reimplemented here for testing."""
    a, b = L - d, d
    prev, cur = 0, 19 ** a
    out = []
    for k in range(K + 1):
        out.append(cur)
        num = (a + b_coef * b - 1122 * k) * cur + 59 * (a + b - k + 1) * prev
        den = 19 * (k + 1)
        q, r = divmod(num, den)
        if r:
            raise AssertionError("non-exact division L=%d d=%d k=%d" % (L, d, k))
        prev, cur = cur, q
    return out


# --------------------------------------- integer common-denominator data ---

def moments_int(L):
    """(Q, Q2, P[0..3], P2[0..3]) with G_d = P[d]/Q, G2_d = P2[d]/Q2.

    G_d  = (59/56)^L ( E_full[(-1/59)^k] - sum_{k<=K} (-1/59)^k P_d(k) ),
    G2_d = (59/56)^(2L) ( E_full[59^-2k] - sum_{k<=K} 59^-2k P_d(k) ),
    with E_full[(-1/59)^k] = (56/59)^L (d=0) or 0, and
    E_full[59^-2k] = (3307/3481)^(L-d) (1/59)^d.  Hence, over the common
    denominators Q = 56^L 20^L 60^3 and Q2 = 56^(2L) 20^L 60^3:

    P_0  = Q - 59^(L-K) S1 60^3,     P_d = -59^(L-K) S1 20^d 60^(3-d) (d>=1),
    P2_d = 59^d 3307^(L-d) 20^L 60^3 - 59^(2L-2K) S2 20^d 60^(3-d),

    with S1 = sum_{k<=K} (-1)^k 59^(K-k) c_k, S2 = sum 59^(2(K-k)) c_k.
    """
    K = K_of(L)
    Q = 56 ** L * 20 ** L * 60 ** 3
    Q2 = 56 ** (2 * L) * 20 ** L * 60 ** 3
    P = [0, 0, 0, 0]
    P2 = [0, 0, 0, 0]
    for d in range(min(3, L) + 1):
        cs = coeffs_direct(L, d, K)
        S1 = S2 = 0
        for k, c in enumerate(cs):
            S1 = 59 * S1 + (-c if k & 1 else c)
            S2 = 3481 * S2 + c
        num1 = 59 ** (L - K) * S1 * 20 ** d * 60 ** (3 - d)
        P[d] = (Q - num1) if d == 0 else -num1
        P2[d] = (59 ** d * 3307 ** (L - d) * 20 ** L * 60 ** 3
                 - 59 ** (2 * L - 2 * K) * S2 * 20 ** d * 60 ** (3 - d))
    return Q, Q2, P, P2


def window_int(L, name, Q, Q2, P, P2):
    """Unreduced integer data of one window.

    mu_g = Ng/(mQ), mu_S = Ns/(hQ), e2_S = N2s/(hQ2),
    var_g = vgn/vgd, var_S = vsn/vsd, mu_g - mu_S = X/(m h Q).
    """
    cg, cs = profiles(L, name)
    cg = tuple(cg) + (0,) * (4 - len(cg))
    cs = tuple(cs) + (0,) * (4 - len(cs))
    m, h = 2 * L + 12, L + 6
    Ng = sum(cg[d] * P[d] for d in range(4))
    Ns = sum(cs[d] * P[d] for d in range(4))
    N2g = sum(cg[d] * P2[d] for d in range(4))
    N2s = sum(cs[d] * P2[d] for d in range(4))
    return {
        "Ng": Ng, "Ns": Ns, "N2g": N2g, "N2s": N2s, "m": m, "h": h,
        "Q": Q, "Q2": Q2,
        "vgn": N2g * m * Q * Q - Ng * Ng * Q2,
        "vgd": m * m * Q * Q * Q2,
        "vsn": N2s * h * Q * Q - Ns * Ns * Q2,
        "vsd": h * h * Q * Q * Q2,
        "X": Ng * h - Ns * m,
    }


# ------------------------------------------------------ sqrt brackets ---

def sqrt_parts(p, q, bits=64):
    """(lo_n, lo_d, hi_n, hi_d): rigorous two-sided bracket of sqrt(p/q)."""
    t = isqrt(p * q * 10 ** (2 * bits))
    return t, q * 10 ** bits, t + 1, q * 10 ** bits


def phi_lower(z):
    return Fr(1, 2) + Fr(100, 251) * (z - z ** 3 / 6 + z ** 5 / 40 - z ** 7 / 336)


def margin():
    return phi_lower(Fr(6, 5)) - Fr(7, 8)


# ------------------------------------------- integer decisions (blocks) ---

def decisions(L, name, Q, Q2, P, P2):
    """All certificate decisions and pins, in unreduced integers.

    Brackets: sqrt(var_g) in [gl_n/gl_d, gu_n/gu_d], sqrt(var_S) in
    [sl_n/sl_d, su_n/su_d], sqrt(n) in [sq_lo, sq_hi = sq_lo+1].
    A decision is proved when the two ends agree (each key below is the
    rigorous one-sided statement named).
    """
    wi = window_int(L, name, Q, Q2, P, P2)
    vgn, vgd, vsn, vsd = wi["vgn"], wi["vgd"], wi["vsn"], wi["vsd"]
    m, h, Q, Q2, X = wi["m"], wi["h"], wi["Q"], wi["Q2"], wi["X"]
    N2s = wi["N2s"]
    n = n_of(L)
    sq_lo, sq_hi = isqrt(n), isqrt(n) + 1
    gl_n, gl_d, gu_n, gu_d = sqrt_parts(vgn, vgd)
    sl_n, sl_d, su_n, su_d = sqrt_parts(vsn, vsd)
    fn, fd = eta_parts(L)
    zn, zd = 6, 5
    mn, md = margin().numerator, margin().denominator

    # d = X/(mhQ) - z sqrt(var_g)/sqrt(n)
    d_hi_le0 = X <= 0 or X * gl_d * sq_hi * zd <= zn * gl_n * m * h * Q
    d_lo_gt0 = X > 0 and X * gu_d * sq_lo * zd > zn * gu_n * m * h * Q
    # eps = 2 f/(sqrt(var_g) sqrt(n))
    eps_lo_gt = 2 * fn * gu_d * md > mn * fd * gu_n * sq_hi
    eps_hi_le = 2 * fn * gl_d * md <= mn * fd * gl_n * sq_lo
    # E = n d^2/(2(e2_S + d f)) at the d endpoints (increasing in d > 0)
    Dn = X * gu_d * sq_lo * zd - zn * gu_n * m * h * Q
    Dd = m * h * Q * gu_d * sq_lo * zd
    E_lo_ge = (Dn > 0 and
               10 * n * Dn * Dn * h * Q2 * fd
               >= 42 * Dd * (N2s * Dd * fd + Dn * fn * h * Q2))
    Un = X * gl_d * sq_hi * zd - zn * gl_n * m * h * Q
    Ud = m * h * Q * gl_d * sq_hi * zd
    E_hi_lt = (Un <= 0 or
               10 * n * Un * Un * h * Q2 * fd
               < 42 * Ud * (N2s * Ud * fd + Un * fn * h * Q2))
    # exact decisions with n instead of isqrt(n)
    d_exact = X > 0 and X * X * n * zd * zd * vgd > zn * zn * vgn * (m * h * Q) ** 2
    eps_exact = 4 * fn * fn * md * md * vgd > mn * mn * vgn * n * fd * fd
    # shift and eps endpoints as exact rationals, then their floor pins
    if X >= 0:
        sh_lo_nd = (sq_lo * X * su_d, m * h * Q * su_n)
        sh_hi_nd = (sq_hi * X * sl_d, m * h * Q * sl_n)
    else:
        sh_lo_nd = (sq_hi * X * sl_d, m * h * Q * sl_n)
        sh_hi_nd = (sq_lo * X * su_d, m * h * Q * su_n)
    ep_lo_nd = (2 * fn * gu_d, fd * gu_n * sq_hi)
    ep_hi_nd = (2 * fn * gl_d, fd * gl_n * sq_lo)
    sh_lo = sh_lo_nd[0] * 10 ** 6 // sh_lo_nd[1]
    sh_hi = sh_hi_nd[0] * 10 ** 6 // sh_hi_nd[1]
    ep_lo = ep_lo_nd[0] * 10 ** 6 // ep_lo_nd[1]
    ep_hi = ep_hi_nd[0] * 10 ** 6 // ep_hi_nd[1]
    E_lo_nd = ((n * Dn * Dn * h * Q2 * fd,
                2 * Dd * (N2s * Dd * fd + Dn * fn * h * Q2)) if Dn > 0 else None)
    E_hi_nd = ((n * Un * Un * h * Q2 * fd,
                2 * Ud * (N2s * Ud * fd + Un * fn * h * Q2)) if Un > 0 else None)
    # the target's one-sided forms
    d_target = X > 0 and X * sq_lo * gu_d * zd > zn * gu_n * m * h * Q
    eps_target = 2 * fn * gl_d * md > mn * fd * gl_n * sq_lo
    sh_target = (sq_lo * X * su_d * 10 ** 6) // (m * h * Q * su_n)
    ep_target = (2 * fn * gl_d * 10 ** 6) // (fd * gl_n * sq_lo)
    return {
        "d_hi_le0": d_hi_le0, "d_lo_gt0": d_lo_gt0,
        "eps_lo_gt": eps_lo_gt, "eps_hi_le": eps_hi_le,
        "E_lo_ge": E_lo_ge, "E_hi_lt": E_hi_lt,
        "d_exact": d_exact, "eps_exact": eps_exact,
        "sh_lo": sh_lo, "sh_hi": sh_hi, "ep_lo": ep_lo, "ep_hi": ep_hi,
        "sh_lo_nd": sh_lo_nd, "sh_hi_nd": sh_hi_nd,
        "ep_lo_nd": ep_lo_nd, "ep_hi_nd": ep_hi_nd, "E_lo_nd": E_lo_nd,
        "E_hi_nd": E_hi_nd,
        "d_target": d_target, "eps_target": eps_target,
        "sh_target": sh_target, "ep_target": ep_target,
    }


def certifies(dc):
    return (dc["d_lo_gt0"] and dc["eps_hi_le"] and dc["E_lo_ge"])


def floor6(x):
    y = x * 10 ** 6
    return y.numerator // y.denominator


def frac_bracket(p, q):
    lo_n, lo_d, hi_n, hi_d = sqrt_parts(p, q)
    return Fr(lo_n, lo_d), Fr(hi_n, hi_d)


def fraction_cross_check(L, Q, Q2, P, P2):
    """The same decisions from Fractions (validates the integer algebra)."""
    for name in WINDOWS:
        wi = window_int(L, name, Q, Q2, P, P2)
        m, h, Q, Q2 = wi["m"], wi["h"], wi["Q"], wi["Q2"]
        mu_g = Fr(wi["Ng"], m * Q)
        mu_S = Fr(wi["Ns"], h * Q)
        e2_S = Fr(wi["N2s"], h * Q2)
        gl, gu = frac_bracket(wi["vgn"], wi["vgd"])
        sl, su = frac_bracket(wi["vsn"], wi["vsd"])
        n = n_of(L)
        sq_lo = isqrt(n)
        f = Fr(*eta_parts(L))
        delta = mu_g - mu_S
        d_lo = delta - Fr(6, 5) * gu / sq_lo
        d_hi = delta - Fr(6, 5) * gl / (sq_lo + 1)
        eps_lo = 2 * f / (gu * (sq_lo + 1))
        eps_hi = 2 * f / (gl * sq_lo)
        E_lo = None
        if d_lo > 0:
            E_lo = n * d_lo ** 2 / (2 * (e2_S + d_lo * f))
        dc = decisions(L, name, Q, Q2, P, P2)
        ck((d_hi <= 0) == dc["d_hi_le0"], "[D] cross d_hi L=%d %s" % (L, name))
        ck((d_lo > 0) == dc["d_lo_gt0"], "[D] cross d_lo L=%d %s" % (L, name))
        ck((eps_lo > margin()) == dc["eps_lo_gt"],
           "[D] cross eps_lo L=%d %s" % (L, name))
        ck((eps_hi <= margin()) == dc["eps_hi_le"],
           "[D] cross eps_hi L=%d %s" % (L, name))
        ck((E_lo is not None and E_lo >= Fr(21, 10)) == dc["E_lo_ge"],
           "[D] cross E L=%d %s" % (L, name))
        ck(floor6(Fr(sq_lo) * delta / su) == dc["sh_target"],
           "[D] cross shift pin L=%d %s" % (L, name))
        ck(floor6(2 * f / (gl * sq_lo)) == dc["ep_target"],
           "[D] cross eps pin L=%d %s" % (L, name))


# --------------------------------------------------------------- blocks ---

def block_A():
    for L in range(2, 41):
        K = K_of(L)
        for d in range(min(3, L) + 1):
            direct = coeffs_direct(L, d, K)
            rec = coeffs_rec(L, d, K)
            ck(direct == rec, "[A] recurrence = direct L=%d d=%d" % (L, d))
            full = coeffs_direct(L, d, L)
            ck(full[:K + 1] == direct, "[A] prefix consistent L=%d d=%d" % (L, d))
            den = 20 ** (L - d) * 60 ** d
            ck(sum(Fr(c, den) for c in full) == 1,
               "[A] P_d normalised L=%d d=%d" % (L, d))
            ck(sum(Fr(k * full[k], den) for k in range(L + 1))
               == Fr(L - d, 20) + Fr(59 * d, 60),
               "[A] P_d mean L=%d d=%d" % (L, d))
    ck(Fr(3307, 3481) == Fr(19, 20) + Fr(1, 20) / 59 ** 2, "[A] A2")
    ck(Fr(1, 59) == Fr(1, 60) + Fr(59, 60) / 59 ** 2, "[A] B2")


def block_B():
    for L in range(2, 61):
        K = K_of(L)
        alpha = Fr(59, 56) ** L
        for d in range(min(3, L) + 1):
            den = 20 ** (L - d) * 60 ** d
            pmf = [Fr(c, den) for c in coeffs_direct(L, d, L)]
            ck(sum(Fr(-1, 59) ** k * pmf[k] for k in range(L + 1))
               == (Fr(56, 59) ** L if d == 0 else Fr(0)),
               "[B] E_full[(-1/59)^k] L=%d d=%d" % (L, d))
            ck(sum(Fr(1, 59) ** (2 * k) * pmf[k] for k in range(L + 1))
               == Fr(3307, 3481) ** (L - d) * Fr(1, 59) ** d,
               "[B] E_full[59^-2k] L=%d d=%d" % (L, d))
            tail1 = alpha * sum(Fr(-1, 59) ** k * pmf[k]
                               for k in range(K + 1, L + 1))
            tail2 = alpha * alpha * sum(Fr(1, 59) ** (2 * k) * pmf[k]
                                       for k in range(K + 1, L + 1))
            Q, Q2, P, P2 = moments_int(L)
            ck(Fr(P[d], Q) == tail1, "[B] G_d = full tail L=%d d=%d" % (L, d))
            ck(Fr(P2[d], Q2) == tail2, "[B] G2_d = full tail L=%d d=%d" % (L, d))
            if L == 60 and d == 0:
                # the k > K tail is not negligible: the identity is not vacuous
                ck(tail1 != 0 and tail2 != 0, "[B] the truncation tail is nonzero")


def circ_dist(x, start, w):
    n = len(x)
    return sum(x[(start + i) % n] != w[i] for i in range(len(w)))


def block_C():
    for L in range(4, 11):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        for name, w in (("AL", "A" * L),
                       ("w0", "C" + "A" * (L - 1)),
                       ("w1", "A" + "C" + "A" * (L - 2)),
                       ("B", "C" + "A" * (L - 2) + "C")):
            cg = [0] * 4
            cs = [0] * 4
            for st in range(len(g)):
                cg[circ_dist(g, st, w)] += 1
            for st in range(len(S)):
                cs[circ_dist(S, st, w)] += 1
            pg, ps = profiles(L, name)
            ck(tuple(cg[:len(pg)]) == tuple(pg),
               "[C] g profile %s L=%d" % (name, L))
            ck(tuple(cs[:len(ps)]) == tuple(ps),
               "[C] S profile %s L=%d" % (name, L))


def parse_table1_note(path, flagged):
    """Rows of a TABLE-BEGIN table; flagged tables carry two extra columns."""
    rows = []
    inside = False
    for line in open(path):
        if "TABLE-BEGIN" in line:
            inside = True
            continue
        if "TABLE-END" in line:
            break
        if inside:
            p = line.split()
            if not p or not p[0].isdigit():
                continue
            if flagged:
                rows.append((int(p[0]), p[1], Fr(p[2]), Fr(p[3]),
                             "".join(p[4:-1]), p[-1]))
            else:
                rows.append((int(p[0]), p[1]) + tuple(Fr(v) for v in p[2:]))
    return rows


def block_D(checked_L):
    note = parse_table1_note("docs/research/x10-o7-dense-506.md", True)
    ck(sorted(set(r[0] for r in note)) ==
       [40000, 41000, 42000, 43000, 44000, 45000, 46000], "[D] table L tuple")
    pins = {}
    for L, name, sh, ep, dflag, epflag in note:
        ck((dflag, epflag) == ("<=0", "yes"),
           "[D] table flags L=%d %s" % (L, name))
        pins.setdefault(L, {})[name] = (int(sh), int(ep))
    for L in pins:
        ck(sorted(pins[L]) == sorted(WINDOWS), "[D] four windows at L=%d" % L)
    # the integer algebra against Fractions at two cheap lengths
    for L in (600, 1000):
        Q, Q2, P, P2 = moments_int(L)
        fraction_cross_check(L, Q, Q2, P, P2)
    for L in checked_L:
        Q, Q2, P, P2 = moments_int(L)
        for name in WINDOWS:
            dc = decisions(L, name, Q, Q2, P, P2)
            ck(dc["d_hi_le0"] and dc["eps_lo_gt"],
               "[D] rigorous failure L=%d %s" % (L, name))
            ck(dc["d_hi_le0"], "[D] d <= 0 L=%d %s" % (L, name))
            ck(dc["eps_lo_gt"], "[D] eps > margin L=%d %s" % (L, name))
            ck(not dc["d_exact"], "[D] exact d > 0 false L=%d %s" % (L, name))
            ck(dc["eps_exact"], "[D] exact eps > margin L=%d %s" % (L, name))
            ck(dc["sh_lo"] == dc["sh_hi"],
               "[D] shift floor pinned L=%d %s" % (L, name))
            ck(dc["ep_lo"] == dc["ep_hi"],
               "[D] eps floor pinned L=%d %s" % (L, name))
            ck((dc["sh_lo"], dc["ep_lo"]) == pins[L][name],
               "[D] Table 1 pin L=%d %s" % (L, name))
            ck(dc["d_target"] == dc["d_exact"],
               "[D] target d form L=%d %s" % (L, name))
            ck(dc["eps_target"] == dc["eps_exact"],
               "[D] target eps form L=%d %s" % (L, name))
            ck((dc["sh_target"], dc["ep_target"]) == pins[L][name],
               "[D] target pins L=%d %s" % (L, name))


def block_E_sweep():
    bad = []
    for L in range(4, 601):
        Q, Q2, P, P2 = moments_int(L)
        cert = {name: decisions(L, name, Q, Q2, P, P2) for name in WINDOWS}
        certified = [name for name in WINDOWS if certifies(cert[name])]
        if not certified:
            bad.append(L)
            if L == 465:
                for name in WINDOWS:
                    dc = cert[name]
                    ck(dc["d_hi_le0"] or dc["eps_lo_gt"] or dc["E_hi_lt"],
                       "[E] 465 fails rigorously %s" % name)
    ck(bad == [465], "[E] sweep uncertified set = {465}, got %r" % (bad,))
    # the be note's --long extension: every L in [601,640] certifies
    for L in range(601, 641):
        Q, Q2, P, P2 = moments_int(L)
        ck(any(certifies(decisions(L, nm, Q, Q2, P, P2)) for nm in WINDOWS),
           "[E] L=%d certifies" % L)
    # at 465: the best positive shift is at B, in [1.2841,1.2842], E in
    # [0.0034,0.0035] (the be note's display)
    Q, Q2, P, P2 = moments_int(465)
    dc = {nm: decisions(465, nm, Q, Q2, P, P2) for nm in WINDOWS}
    s_lo, s_hi = dc["B"]["sh_lo_nd"], dc["B"]["sh_hi_nd"]
    ck(s_lo[0] * 10000 >= 12841 * s_lo[1], "[E] 465 B shift >= 1.2841")
    ck(s_hi[0] * 10000 <= 12842 * s_hi[1], "[E] 465 B shift <= 1.2842")
    for nm in WINDOWS:
        if nm == "B":
            continue
        o = dc[nm]["sh_hi_nd"]
        ck(o[0] * 10000 <= 12841 * o[1], "[E] 465 best shift is B (%s)" % nm)
    e_lo, e_hi = dc["B"]["E_lo_nd"], dc["B"]["E_hi_nd"]
    ck(e_lo[0] * 10000 >= 34 * e_lo[1], "[E] 465 B E >= 0.0034")
    ck(e_hi[0] * 10000 <= 35 * e_hi[1], "[E] 465 B E <= 0.0035")
    # the be Table 1, parsed from the be note itself
    rows = parse_table1_note("docs/research/x10-o7-be-506.md", False)
    ck(len(rows) == 13, "[E] be table has 13 rows")
    for L, name, sh_lb, E_lb, eps_ub in rows:
        Q, Q2, P, P2 = moments_int(L)
        cert = {nm: decisions(L, nm, Q, Q2, P, P2) for nm in WINDOWS}
        got = [nm for nm in WINDOWS if certifies(cert[nm])]
        ck(got and got[0] == name, "[E] be table window L=%d" % L)
        dc = cert[name]
        ck(dc["d_lo_gt0"], "[E] be table d > 0 L=%d" % L)
        ck(dc["sh_lo_nd"][0] * sh_lb.denominator
           >= sh_lb.numerator * dc["sh_lo_nd"][1],
           "[E] be table shift L=%d" % L)
        ck(dc["E_lo_nd"] is not None
           and dc["E_lo_nd"][0] * E_lb.denominator
           >= E_lb.numerator * dc["E_lo_nd"][1],
           "[E] be table E L=%d" % L)
        ck(dc["ep_hi_nd"][0] * eps_ub.denominator
           <= eps_ub.numerator * dc["ep_hi_nd"][1],
           "[E] be table eps L=%d" % L)


def block_F_5000():
    L = 5000
    Q, Q2, P, P2 = moments_int(L)
    dc = decisions(L, "w0", Q, Q2, P, P2)
    ck(certifies(dc), "[F] L=5000 w0 certifies")
    sh, ep = Fr(47261, 50), Fr(109, 10 ** 10)
    ck(dc["sh_lo_nd"][0] * sh.denominator >= sh.numerator * dc["sh_lo_nd"][1],
       "[F] L=5000 shift pin")
    E_lb = Fr(445558)
    ck(dc["E_lo_nd"] is not None
       and dc["E_lo_nd"][0] * E_lb.denominator >= E_lb.numerator * dc["E_lo_nd"][1],
       "[F] L=5000 E pin")
    ck(dc["ep_hi_nd"][0] * ep.denominator <= ep.numerator * dc["ep_hi_nd"][1],
       "[F] L=5000 eps pin")


def block_G_m0(checked_L):
    for L in checked_L:
        K = K_of(L)
        j = K + 1
        T = Fr(comb(L, j) * 19 ** (L - j), 20 ** L)
        cs = {d: coeffs_direct(L, d, j)[j] for d in range(3)}
        Gmin = min(Fr(cs[d] * 20 ** d, cs[0] * 60 ** d) for d in range(3))
        n = n_of(L)
        mu = Fr(103, 100) * n * T
        s = None
        for num in range(1, 500):          # brute force over the grid
            cand = Fr(num, 1000)
            if 333 * cand * cand * n * T * Gmin >= 212:
                s = cand
                break
        ck(s is not None, "[G] m0 grid point exists L=%d" % L)
        ck((1 + Fr(120, L) * mu) * (Fr(102, 100) * s + Fr(1, 1000)) < Fr(3, 8),
           "[G] m0 certificate L=%d" % L)
        for d in range(3):
            if d == 0:
                Rd = Fr(1)
            elif d == 1:
                Rd = (Fr(L - j, 19) + 59 * j) / L
            else:
                Rd = (Fr((L - j) * (L - j - 1), 361)
                      + Fr(2 * 59 * j * (L - j), 19) + 59 * 59 * j * (j - 1)) / (L * (L - 1))
            ck(Fr(cs[d] * 20 ** d, cs[0] * 60 ** d) == Rd / 3 ** d,
               "[G] R_d closed form L=%d d=%d" % (L, d))


# ---------------------------------------------------------- mutations ---

def mutation_harness():
    """Twelve mutations of the target verifier, against selected target blocks."""
    import importlib.util
    path = "docs/research/verify_506_x10_o7_dense.py"
    src = open(path).read()
    spec = importlib.util.spec_from_file_location("target_dense", path)

    def fresh(mutated_src):
        mod = importlib.util.module_from_spec(spec)
        exec(compile(mutated_src, path, "exec"), mod.__dict__)
        return mod

    def kill_run(mod, slow=False):
        """Run selected blocks; return the first block that fails, or ''."""
        for fn in (mod.block_A, mod.block_B, mod.block_G):
            try:
                fn()
            except SystemExit:
                return fn.__name__
        for tag, fn, args in (("block_E", mod.block_E, ((40000,),)),
                             ("block_F", mod.block_F, ((40000,),)),
                             ("block_H", mod.block_H, ())):
            try:
                fn(*args)
            except SystemExit:
                return tag
        if slow:
            try:
                mod.block_C()
            except SystemExit:
                return "block_C"
        return ""

    mutations = [
        ("recurrence 1121 -> 1120",
         src.replace("def iter_coeffs(L, d, b_coef=1121):",
                     "def iter_coeffs(L, d, b_coef=1120):")),
        ("truncation K -> K-1 in coeff_sums",
         src.replace("    for k in range(K + 1):\n        c = next(gen)",
                     "    for k in range(K):\n        c = next(gen)")),
        ("z = 6/5 -> 3/2",
         src.replace("z=Fr(6, 5)", "z=Fr(3, 2)")),
        ("margin -> 1/10",
         src.replace("return phi_lower(Fr(6, 5)) - Fr(7, 8)",
                     "return Fr(1, 10)")),
        ("sqrt_upper_parts -> sqrt_lower_parts",
         src.replace("    return isqrt(p * q * 10 ** (2 * bits)) + 1, q * 10 ** bits",
                     "    return isqrt(p * q * 10 ** (2 * bits)), q * 10 ** bits")),
        ("B window S profile (0,2,6,L-2) -> (2,0,6,L-2)",
         src.replace("return (1, 2, 13, 2 * L - 4), (0, 2, 6, L - 2)",
                     "return (1, 2, 13, 2 * L - 4), (2, 0, 6, L - 2)")),
        ("DENSE pin 40000 w1 shift -32 -> -31",
         src.replace('40000: {"w1": (-32, 37058)', '40000: {"w1": (-31, 37058)')),
        ("TABLE1 398 w1 shift 13431/50 -> 13432/50",
         src.replace("398 w1 13431/50", "398 w1 13432/50")),
        ("Q2 scaled by 59",
         src.replace("Q2 = 56 ** (2 * L) * 20 ** L * 60 ** 3",
                     "Q2 = 56 ** (2 * L) * 20 ** L * 60 ** 3 * 59")),
        ("n_of drops (B+3)",
         src.replace("return B_factor * B ** 4 * (B + 3)",
                     "return B_factor * B ** 4")),
        ("atom ratio denominator 60 -> 20 in Gatom",
         src.replace("return Fr(coeff_at(L, d, j) * 20 ** d, coeff_at(L, 0, j) * 60 ** d)",
                     "return Fr(coeff_at(L, d, j) * 20 ** d, coeff_at(L, 0, j) * 20 ** d)")),
        ("sqn isqrt(n) -> n in certificate_ints",
         src.replace("    sqn = isqrt(n)\n    K = K_of(L)",
                     "    sqn = n\n    K = K_of(L)")),
        # the three forms of the first verifier commit f9978f28, reverted
        ("revert f9978f28: drop z_den in d_pos_sqrt",
         src.replace("X * sqn * gu_d * zd > zn * gu_n * m * h * Q",
                     "X * sqn * gu_d > zn * gu_n * m * h * Q")),
        ("revert f9978f28: d_pos_exact without z_den^2",
         src.replace("X * X * sqn * sqn * zd * zd * vgd > zn * zn * vgn * (m * h * Q) ** 2",
                     "X * X * vgd * n > zn * zn * vgn * (m * h * Q) ** 2")),
        ("revert f9978f28: mixed eps form as eps_gt",
         src.replace("eps_gt = eps_n * md > mn * eps_d",
                     "eps_gt = 4 * fn * fn * md * md * vgd > mn * mn * vgn * n * fd * fd")),
    ]
    killed = 0
    for i, (label, msrc) in enumerate(mutations, 1):
        ck(msrc != src, "[H] mutation %d applied: %s" % (i, label))
        mod = fresh(msrc)
        where = kill_run(mod, slow=("TABLE1" in label))
        print("  mutation %2d: %-52s %s"
              % (i, label, "killed by " + where if where else "SURVIVED"))
        killed += bool(where)
    ck(killed >= 8, "[H] at least 8 of %d mutations killed (got %d)"
       % (len(mutations), killed))


# ---------------------------------------------------------------- main ---

def main():
    argv = sys.argv[1:]
    long = "--long" in argv
    only = None
    if "--only" in argv:
        only = set(argv[argv.index("--only") + 1].split(","))
    t0 = time.time()

    def run(tag, fn, *args):
        if only is not None and tag not in only:
            return
        t = time.time()
        print("[%s] start (%d checks so far)" % (tag, CHECKS), flush=True)
        fn(*args)
        print("[%s] done, %d checks, %.1fs" % (tag, CHECKS, time.time() - t),
              flush=True)

    dense_L = ((40000, 41000, 42000, 43000, 44000, 45000, 46000) if long
               else (40000, 46000))
    run("A", block_A)
    run("B", block_B)
    run("C", block_C)
    run("D", block_D, dense_L)
    run("E", block_E_sweep)
    run("F", block_F_5000)
    run("G", block_G_m0, dense_L)
    if "--mutations" in argv:
        run("H", mutation_harness)
    print("OK (%d exact checks, %.1fs)" % (CHECKS, time.time() - t0))


if __name__ == "__main__":
    main()
