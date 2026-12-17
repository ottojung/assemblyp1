#!/usr/bin/env python3
"""Independent audit verifier for docs/research/lemmaw-llt-506.md (#506, M2, O7).

Written from scratch for the o7lltaudit packet.  No code is shared with
verify_506_lemmaw_llt.py or with any other 506 verifier: the read law is
re-derived by complete enumeration of every read at small L, the profile
coefficients by an exact integer recurrence validated against the direct
binomial convolution, the Hellinger brackets from exact rational laws, and
the joint second moments from an integer-scaled joint mismatch DP that is
itself checked against complete read enumeration.

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision (floats appear only in the final print).

    python3 docs/research/verify_506_lemmaw_llt_audit.py
"""

from fractions import Fraction as Fr
from itertools import product
from math import comb

CHECKS = 0


def check(cond, what):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + what)


# ------------------------------------------------------------------ basics
AA = "ACGT"


def kmat(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def mmat(a, b):
    return Fr(59, 56) if a == b else Fr(-1, 56)


def inverse_4x4(mat):
    """Exact Gauss-Jordan inverse of a 4x4 rational matrix."""
    n = 4
    aug = [[Fr(mat[i][j]) for j in range(n)] +
           [Fr(1) if i == j else Fr(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        aug[col] = [e / p for e in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [e - f * q for e, q in zip(aug[r], aug[col])]
    return [[aug[i][n + j] for j in range(n)] for i in range(n)]


def windows(x, L):
    h = len(x)
    return ["".join(x[(s + i) % h] for i in range(L)) for s in range(h)]


def two_run(L):
    """The in-class two-run witness pair (S, g) of the note."""
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def profile(x, w):
    """d -> fraction of start windows at Hamming distance d from w."""
    h = len(x)
    cnt = {}
    for v in windows(x, len(w)):
        d = sum(1 for a, b in zip(v, w) if a != b)
        cnt[d] = cnt.get(d, 0) + 1
    return {d: Fr(c, h) for d, c in cnt.items()}


def eta(L):
    return Fr(59, 56) ** L / Fr(59) ** (L // 25 + 1)


def start_weight(x, h, Y, s):
    """prod_i k60(x_(s+i), Y_i) as an integer numerator over 60^L."""
    pr = 1
    for i in range(len(Y)):
        pr *= 57 if x[(s + i) % h] == Y[i] else 1
    return pr


# ------------------------------------------------- exact profile polynomium
def mm_coeff_direct(d, L):
    """Coefficients of (19+z)^(L-d) (1+59z)^d by binomial convolution."""
    out = [0] * (L + 1)
    for j in range(L - d + 1):
        cj = comb(L - d, j) * 19 ** (L - d - j)
        for i in range(d + 1):
            out[j + i] += cj * comb(d, i) * 59 ** i
    return out


def mm_coeff_rec(d, L):
    """Same coefficients from 19(k+1)h_{k+1} = (L+1120d-1122k)h_k
    + 59(L-k+1)h_{k-1} (logarithmic derivative of the generating function)."""
    prev, cur = 0, 19 ** (L - d)
    out = [cur]
    for k in range(L):
        num = (L + 1120 * d - 1122 * k) * cur + 59 * (L - k + 1) * prev
        assert num % (19 * (k + 1)) == 0
        prev, cur = cur, num // (19 * (k + 1))
        out.append(cur)
    return out


# ------------------------------------------------------------- block [A]
def block_A():
    K = [[kmat(a, b) for b in AA] for a in AA]
    M = [[mmat(a, b) for b in AA] for a in AA]
    inv = inverse_4x4(K)
    for i in range(4):
        for j in range(4):
            check(M[i][j] == inv[i][j], "[A] M is the exact inverse of K")
            check(sum(K[i][c] * M[c][j] for c in range(4)) ==
                  (Fr(1) if i == j else Fr(0)), "[A] K M = I")

    for L in (2, 3, 10, 24, 25, 26, 100, 101):
        check(eta(L + 25) * 56 ** 25 == eta(L) * 59 ** 24, "[A] eta shift")
    check(59 ** 24 < 56 ** 25, "[A] eta decreasing (exact factor)")
    check(all(eta(L + 25) < eta(L) for L in range(2, 60)), "[A] eta decreasing")

    # (SD): the exact polynomial identity, checked two independent ways.
    for L in range(2, 41):
        lhs = [0] * (L + 1)
        for d, coef in ((0, 1), (1, -2), (2, 1)):
            for k, c in enumerate(mm_coeff_direct(d, L)):
                # 9*20^L * c/(20^(L-d) 60^d) = 9*c/3^d
                num = 9 * c
                check(num % 3 ** d == 0, "[A] integral scale")
                lhs[k] += coef * (num // 3 ** d)
        rhs = [56 * 56]
        rhs = conv(rhs, [1, -2, 1])
        for _ in range(L - 2):
            rhs = conv(rhs, [19, 1])
        check(lhs == rhs, "[A] second-difference collapse L=%d" % L)
    # and symbolically: (3(19+z) - (1+59z))^2 = 56^2 (1-z)^2 as polynomials
    a = [19, 1]
    b = [1, 59]
    three_a_minus_b = [3 * a[0] - b[0], 3 * a[1] - b[1]]
    check(conv(three_a_minus_b, three_a_minus_b) ==
          conv([56 * 56], [1, -2, 1]), "[A] symbolic (SD) identity")


def conv(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return out


# ------------------------------------------------------------- block [B]
def read_k_weights(x, w):
    """Complete enumeration of every read Y: k -> sum_s prod_i k60(.,.),
    where the read probability is weight/(|x| 60^L)."""
    h = len(x)
    L = len(w)
    out = {}
    for Y in product(AA, repeat=L):
        sw = 0
        for s in range(h):
            pr = 1
            for i in range(L):
                pr *= 57 if x[(s + i) % h] == Y[i] else 1
            sw += pr
        k = sum(1 for i in range(L) if Y[i] != w[i])
        out[k] = out.get(k, 0) + sw
    return out


def t_value(x_start_window, w):
    """T_w(Y) for a read whose one window is v (T is a product over i)."""
    v = x_start_window
    return Fr(59, 56) ** len(w) * Fr(-1, 59) ** sum(1 for a, b in zip(v, w) if a != b)


def block_B():
    for L in range(2, 6):
        S, g = two_run(L)
        for x in (S, g):
            h = len(x)
            T = windows(x, L)
            for w in T[:3] + ["A" * L, "C" + "A" * (L - 1)]:
                brute = read_k_weights(x, w)
                poly = {}
                for d, wt in profile(x, w).items():
                    cnt = wt * h
                    check(cnt.denominator == 1, "[B] integer counts")
                    for k, c in enumerate(mm_coeff_direct(d, L)):
                        poly[k] = poly.get(k, 0) + int(cnt) * c * 3 ** (L - d)
                check({k: v for k, v in poly.items() if v} ==
                      {k: v for k, v in brute.items() if v},
                      "[B] complete read enumeration = profile formula L=%d" % L)

    # mean identity and far-mean form by complete enumeration
    for L in range(2, 6):
        S, g = two_run(L)
        for x in (S, g):
            h = len(x)
            T = windows(x, L)
            for w in T[:4]:
                mean_T = Fr(0)
                mean_F = Fr(0)
                mean_near = Fr(0)
                K = L // 25
                for Y in product(AA, repeat=L):
                    wgt = 0
                    for s in range(h):
                        pr = 1
                        for i in range(L):
                            pr *= kmat(x[(s + i) % h], Y[i])
                        wgt += pr
                    pY = wgt / h
                    k = sum(1 for i in range(L) if Y[i] != w[i])
                    Tw = Fr(59, 56) ** L * Fr(-1, 59) ** k
                    mean_T += pY * Tw
                    if k > K:
                        mean_F += pY * Tw
                    else:
                        mean_near += pY * Tw
                check(mean_T == profile(x, w).get(0, Fr(0)),
                      "[B] mean identity E_x[T_w] = p_x(w)")
                check(mean_F == profile(x, w).get(0, Fr(0)) - mean_near,
                      "[B] far mean = clean mass - near bias")
                check(abs(mean_F) <= eta(L), "[B] |phi| <= eta")

    # the law of F_w itself: brute force vs the pushforward of the profile law
    for L in range(2, 6):
        S, g = two_run(L)
        K = L // 25
        for x in (S, g):
            h = len(x)
            for w in windows(x, L)[:3]:
                brute = {}
                for Y in product(AA, repeat=L):
                    wgt = Fr(0)
                    for s in range(h):
                        pr = Fr(1)
                        for i in range(L):
                            pr *= kmat(x[(s + i) % h], Y[i])
                        wgt += pr
                    k = sum(1 for i in range(L) if Y[i] != w[i])
                    val = Fr(59, 56) ** L * Fr(-1, 59) ** k if k > K else Fr(0)
                    brute[val] = brute.get(val, Fr(0)) + wgt / h
                push = {}
                for d, wt in profile(x, w).items():
                    den = 20 ** (L - d) * 60 ** d
                    for k, c in enumerate(mm_coeff_direct(d, L)):
                        if c:
                            val = Fr(59, 56) ** L * Fr(-1, 59) ** k if k > K else Fr(0)
                            push[val] = push.get(val, Fr(0)) + wt * Fr(c, den)
                check(brute == push, "[B] law of F_w L=%d" % L)

    # alternating sums: E[(-1/59)^k] = (56/59)^(L-d) * 0^d
    for L in range(2, 41):
        for d in range(0, min(L, 6) + 1):
            acc = sum((Fr(c, 20 ** (L - d) * 60 ** d) * Fr(-1, 59) ** k
                       for k, c in enumerate(mm_coeff_direct(d, L)) if c), Fr(0))
            want = Fr(56, 59) ** L if d == 0 else Fr(0)
            check(acc == want, "[B] alternating sum L=%d d=%d" % (L, d))

    # the atom scale: F_w/eta_L = (-1)^k 59^(K+1-k), not (-1)^k 59^-k
    for L in (10, 24, 25, 50):
        K = L // 25
        for k in (K + 1, K + 2):
            true_val = Fr(59, 56) ** L * Fr(-1, 59) ** k / eta(L)
            check(true_val == Fr(-1) ** k * Fr(59) ** (K + 1 - k),
                  "[B] atom value")
            check(true_val != Fr(-1) ** k * Fr(1, 59) ** k or K == -1,
                  "[B] the note's (-1)^k 59^-k is not the atom value when K+1>0")


# ------------------------------------------------------------- block [C]
def far_law(x, w):
    """Exact far-only law of k under truth x, and the far mass."""
    L = len(w)
    K = L // 25
    P = {}
    for d, wt in profile(x, w).items():
        den = 20 ** (L - d) * 60 ** d
        for k, c in enumerate(mm_coeff_direct(d, L)):
            if c and k > K:
                P[k] = P.get(k, Fr(0)) + wt * Fr(c, den)
    m = sum(P.values(), Fr(0))
    return {k: v / m for k, v in P.items()}, m


def actual_law(x, w):
    """Exact law of F_w/eta_L: the atom (-1)^k 59^(K+1-k), plus the zero atom."""
    L = len(w)
    K = L // 25
    out = {}
    far = Fr(0)
    for d, wt in profile(x, w).items():
        den = 20 ** (L - d) * 60 ** d
        for k, c in enumerate(mm_coeff_direct(d, L)):
            if c and k > K:
                val = Fr(-1) ** k * Fr(59) ** (K + 1 - k)
                out[val] = out.get(val, Fr(0)) + wt * Fr(c, den)
                far += wt * Fr(c, den)
    out[Fr(0)] = 1 - far
    return out, far


def h_bracket(P, Q):
    lo, hi = Fr(0), Fr(0)
    for k in set(P) | set(Q):
        p, q = P.get(k, Fr(0)), Q.get(k, Fr(0))
        if p == q:
            continue
        lo += (p - q) ** 2 / (2 * (p + q))
        if q > 0:
            hi += (p - q) ** 2 / q
    return lo, hi


def dec(s):
    """Exact rational value of a decimal literal such as 1.345973e-02."""
    s = s.strip()
    if "e" in s:
        mant, ex = s.split("e")
        ex = int(ex)
    else:
        mant, ex = s, 0
    return Fr(mant) * Fr(10) ** ex


def close(mine, shown, tol_den):
    """|mine - shown| <= shown / tol_den (relative comparison, exact)."""
    return abs(mine - shown) * tol_den <= abs(shown)


# the note's Section 5 table (L, lo, hi, L^2 hi)
NOTE_TABLE = [
    (4, "1.345973e-02", "7.095632e-02", "1.135302"),
    (6, "3.758081e-03", "1.698484e-02", "0.611454"),
    (8, "1.464493e-03", "6.282585e-03", "0.402085"),
    (10, "6.912986e-04", "2.896080e-03", "0.289608"),
    (12, "3.685984e-04", "1.524595e-03", "0.219542"),
    (14, "2.137265e-04", "8.772709e-04", "0.171945"),
    (16, "1.317817e-04", "5.382315e-04", "0.137787"),
    (18, "8.520651e-05", "3.468079e-04", "0.112365"),
    (20, "5.725123e-05", "2.324355e-04", "0.092974"),
    (22, "3.973771e-05", "1.610171e-04", "0.077932"),
    (24, "2.837992e-05", "1.148135e-04", "0.066133"),
]


def block_C():
    rows = {}
    for L in range(4, 25):
        S, g = two_run(L)
        w = "A" * L
        P, mg = far_law(g, w)
        Q, ms = far_law(S, w)
        lo, hi = h_bracket(P, Q)
        check(lo <= hi, "[C] bracket order L=%d" % L)
        check(hi * L * L <= Fr(6, 5), "[C] L^2 hi <= 6/5 L=%d" % L)
        rows[L] = (lo, hi, mg, ms)
    for (L, (lo, hi, mg, ms)), (L2, (lo2, hi2, _, _)) in zip(
            sorted(rows.items()), sorted(rows.items())[1:]):
        check(L2 == L + 1 and hi2 < hi, "[C] hi decreasing")
        check(mg < ms, "[C] far mass difference negative L=%d" % L)
    # the far mass difference is displayed from -0.0393089 (L=4) to -0.0046972
    check(close(rows[4][2] - rows[4][3], dec("-0.0393089"), 10 ** 6),
          "[C] displayed far mass L=4")
    check(close(rows[24][2] - rows[24][3], dec("-0.0046972"), 10 ** 5),
          "[C] displayed far mass L=24")

    for L, s_lo, s_hi, s_l2 in NOTE_TABLE:
        lo, hi = rows[L][0], rows[L][1]
        check(close(lo, dec(s_lo), 10 ** 6), "[C] displayed lo L=%d" % L)
        check(close(hi, dec(s_hi), 10 ** 6), "[C] displayed hi L=%d" % L)
        check(close(hi * L * L, dec(s_l2), 10 ** 5),
              "[C] displayed L^2 hi L=%d" % L)

    # the table is the CONDITIONAL far law, not the law of F_w: the exact
    # brackets of the actual law differ on every L = 4..10.
    for L in range(4, 11):
        S, g = two_run(L)
        w = "A" * L
        Pa, fa = actual_law(g, w)
        Qa, fb = actual_law(S, w)
        alo, ahi = h_bracket(Pa, Qa)
        check(ahi != rows[L][1], "[C] actual-law hi differs from the table")
        check(alo != rows[L][0], "[C] actual-law lo differs from the table")
        check(ahi * L * L <= Fr(6, 5), "[C] actual-law L^2 hi <= 6/5 L=%d" % L)
        check(sum(Pa.values()) == 1 and sum(Qa.values()) == 1,
              "[C] actual law is a probability law")

    # too weak at n = n_L: n_L <= 5121 max(C0,1) L^5 gives
    # n H^2 <= 5121*(6/5) L^3 = 6145.2 L^3 = 30726/5 L^3, which exceeds
    # 9/16 for every L >= 1.
    check(Fr(5121) * Fr(6, 5) == Fr(30726, 5), "[C] 5121*6/5 = 30726/5")
    check(Fr(30726, 5) < 6146 and Fr(30726, 5) > 6145,
          "[C] 30726/5 = 6145.2 lies strictly between 6145 and 6146")
    for L in (2, 4, 10, 100, 10 ** 4):
        check(Fr(30726, 5) * L ** 3 > Fr(9, 16), "[C] the table is too weak")

    # full-word read law H^2(S vs g), displayed as floats at L = 2..8:
    # exact rational brackets at L = 2..5 contain the displayed values.
    shown = {2: "4.81e-02", 3: "4.25e-02", 4: "3.81e-02", 5: "3.45e-02"}
    for L in range(2, 6):
        S, g = two_run(L)
        hS, hg = len(S), len(g)
        P, Ql = {}, {}
        for Y in product(AA, repeat=L):
            wS = sum(start_weight(S, hS, Y, s) for s in range(hS))
            wg = sum(start_weight(g, hg, Y, s) for s in range(hg))
            if wS:
                P[Y] = Fr(wS, hS * 60 ** L)
            if wg:
                Ql[Y] = Fr(wg, hg * 60 ** L)
        lo, hi = h_bracket(P, Ql)
        check(lo <= dec(shown[L]) <= hi,
              "[C] full-word H^2 display L=%d inside the exact bracket" % L)
    # exact bracket at L = 100: the note's float evidence value 1.4e-7 is
    # decided against it (it lies below the exact lower bracket).
    L, shown = 100, "1.4e-07"
    S, g = two_run(L)
    w = "A" * L
    P, mg = far_law(g, w)
    Q, ms = far_law(S, w)
    lo, hi = h_bracket(P, Q)
    check(not (lo <= dec(shown) <= hi),
          "[C] 1.4e-7 lies outside the exact bracket at L=100")
    # L = 1000: the exact bracket is [2.241029e-11, 8.964234e-11] (computed
    # once in the review); the note's 2.2e-11 is the 2-digit rounding of the
    # lower end, so it is recorded as consistent there, not checked here
    # (the exact rational bracket at L = 1000 costs minutes).


# ------------------------------------------------------------- block [D]
def joint_int(v, w, wp):
    """Joint law of (k1,k2) for a read whose start window is v, as integers
    over the common denominator 3600^L."""
    dp = {(0, 0): 1}
    for i in range(len(w)):
        if w[i] == wp[i]:
            p0 = 3420 if v[i] == w[i] else 60
            cell = {(0, 0): p0, (1, 1): 3600 - p0}
        else:
            pw = 3420 if v[i] == w[i] else 60
            pwp = 3420 if v[i] == wp[i] else 60
            cell = {(0, 1): pw, (1, 0): pwp, (1, 1): 3600 - pw - pwp}
        nd = {}
        for (a, b), pr in dp.items():
            for (c, e), pc in cell.items():
                nd[(a + c, b + e)] = nd.get((a + c, b + e), 0) + pr * pc
        dp = nd
    return dp


def second_moment_scaled(x, w, wp):
    """E_x[F_w F_wp] / (eta_L^2 59^(2K+2)), exactly."""
    L = len(w)
    K = L // 25
    h = len(x)
    tot = Fr(0)
    for v in windows(x, L):
        for (k1, k2), pr in joint_int(v, w, wp).items():
            if k1 > K and k2 > K:
                tot += Fr(pr, 3600 ** L) * Fr(-1) ** (k1 + k2) * Fr(1, 59) ** (k1 + k2)
    return tot / h


def phi_scaled(x, w):
    """phi_x(w)/eta_L / 59^(K+1), exactly."""
    L = len(w)
    K = L // 25
    out = Fr(0)
    for d, wt in profile(x, w).items():
        den = 20 ** (L - d) * 60 ** d
        out += wt * sum((Fr(c, den) * Fr(-1) ** k * Fr(1, 59) ** k
                         for k, c in enumerate(mm_coeff_direct(d, L))
                         if c and k > K), Fr(0))
    return out


def joint_by_enumeration(x, w, wp):
    """E_x[F_w F_wp] by complete read enumeration."""
    h = len(x)
    L = len(w)
    K = L // 25
    tot = Fr(0)
    for Y in product(AA, repeat=L):
        wgt = Fr(0)
        for s in range(h):
            pr = Fr(1)
            for i in range(L):
                pr *= kmat(x[(s + i) % h], Y[i])
            wgt += pr
        k1 = sum(1 for i in range(L) if Y[i] != w[i])
        k2 = sum(1 for i in range(L) if Y[i] != wp[i])
        if k1 > K and k2 > K:
            f1 = Fr(59, 56) ** L * Fr(-1, 59) ** k1
            f2 = Fr(59, 56) ** L * Fr(-1, 59) ** k2
            tot += (wgt / h) * f1 * f2
    return tot


def pivots_ldl(mat):
    n = len(mat)
    A = [row[:] for row in mat]
    out = []
    for j in range(n):
        p = A[j][j]
        out.append(p)
        if p == 0:
            continue
        for i in range(j + 1, n):
            if A[i][j] != 0:
                f = A[i][j] / p
                for k in range(j, n):
                    A[i][k] -= f * A[j][k]
    return out


def covariance_entry(g, w, wp, cache):
    key = (w, wp) if w <= wp else (wp, w)
    if key not in cache:
        sm = second_moment_scaled(g, w, wp)
        pw = phi_scaled(g, w)
        pwp = phi_scaled(g, wp)
        cache[key] = sm - pw * pwp
    return cache[key]


def block_D():
    # the DP against complete enumeration at L = 4, 5
    for L in (4, 5):
        S, g = two_run(L)
        T = sorted(set(windows(g, L)))
        K = L // 25
        for w, wp in ((T[0], T[0]), (T[0], T[1]), (T[1], T[2])):
            brute = joint_by_enumeration(g, w, wp) / eta(L) ** 2
            dp = second_moment_scaled(g, w, wp) * Fr(59) ** (2 * K + 2)
            check(brute == dp, "[D] joint DP = complete enumeration L=%d" % L)

    # full (H-cov) at L = 4..10: pivots of M - I/(24L) are >= 0 and >= 1/40
    mins = {}
    for L in range(4, 11):
        S, g = two_run(L)
        T = sorted(set(windows(g, L)))
        cache = {}
        scale = Fr(59) ** (2 * (L // 25 + 1))
        c = Fr(1, 24 * L)
        mat = []
        for w in T:
            row = []
            for wp in T:
                val = scale * covariance_entry(g, w, wp, cache)
                row.append(val - (c if w == wp else 0))
            mat.append(row)
        piv = pivots_ldl(mat)
        check(all(p >= 0 for p in piv), "[D] H-cov PSD L=%d" % L)
        mins[L] = min(piv)
        check(mins[L] >= Fr(1, 40), "[D] all pivots >= 1/40 L=%d" % L)

    # middle block: pairwise distance 2, constant diagonal and off-diagonal;
    # d - c >= 1/(24L).  The note's proof sentence "all middle windows have
    # the same distance profile to every window of T(g)" is false at L = 4
    # (counterexample below), but the constant covariance still holds by
    # rotation invariance: the pair multiset {(d(v,w),d(v,w'))} over the
    # uniform start v is the same for every pair of middle windows.
    mid_vals = {}
    for L in range(4, 17):
        S, g = two_run(L)
        T = sorted(set(windows(g, L)))
        mid = [w for w in T if w.count("C") == 1 and
               w not in ("C" + "A" * (L - 1), "A" * (L - 1) + "C")]
        check(len(mid) == L - 2, "[D] middle count L=%d" % L)
        if L == 4:
            u, up = mid[0], mid[1]
            row_u = [sum(1 for a, b in zip(u, t) if a != b) for t in T]
            row_up = [sum(1 for a, b in zip(up, t) if a != b) for t in T]
            check(sorted(row_u) == sorted(row_up),
                  "[D] L=4 distance multiset of middles equal")
            check(row_u != row_up,
                  "[D] L=4 distance profile vector of middles differs")
            check(sorted(row_u) in ([0, 1, 2, 2, 2, 3],),
                  "[D] L=4 distance multiset value")
        for i, w in enumerate(mid):
            for wp in mid[i + 1:]:
                check(sum(1 for a, b in zip(w, wp) if a != b) == 2,
                      "[D] pairwise distance 2 L=%d" % L)
        # pair multiset over starts is pair-independent (rotation invariance)
        base = None
        pair_list = [(mid[0], mid[1]), (mid[0], mid[-1])]
        if len(mid) >= 3:
            pair_list.append((mid[1], mid[2]))
        for w, wp in pair_list:
            ms = sorted((sum(1 for a, b in zip(v, w) if a != b),
                         sum(1 for a, b in zip(v, wp) if a != b))
                        for v in windows(g, L))
            if base is None:
                base = ms
            check(ms == base, "[D] pair multiset equal L=%d" % L)
        cache = {}
        scale = Fr(59) ** (2 * (L // 25 + 1))
        pairs = [(i, j) for i in range(len(mid)) for j in range(i, len(mid))]
        if L > 10:
            keep = {(0, 0), (0, 1), (1, 2), (0, len(mid) - 1),
                    (len(mid) - 1, len(mid) - 1)}
            pairs = [p for p in pairs if p in keep]
        vals = {(i, j): scale * covariance_entry(g, mid[i], mid[j], cache)
                for i, j in pairs}
        diag_vals = {v for (i, j), v in vals.items() if i == j}
        off_vals = {v for (i, j), v in vals.items() if i != j}
        check(len(diag_vals) == 1, "[D] constant diagonal L=%d" % L)
        check(len(off_vals) == 1, "[D] constant off-diagonal L=%d" % L)
        d = diag_vals.pop()
        c = off_vals.pop()
        check(d - c >= Fr(1, 24 * L), "[D] middle block d-c >= 1/(24L) L=%d" % L)
        mid_vals[L] = d - c
        # the block minimum is only a NECESSARY condition for (H-cov): the
        # block eigenvalues are d-c and d+(L-3)c, so d-c >= thr does not by
        # itself give lambda_min(M) >= thr.  (H-cov) itself is the LDL check.
    check(mid_vals[4] != dec("0.0324"),
          "[D] the note's 0.0324 is not d-c at L=4 in these units")

    # the displayed eigenvalue structure of a constant diagonal/off-diagonal
    # block: for M = (d-c)I + cJ of size m, M(e_i - e_{i+1}) = (d-c)(e_i - e_{i+1})
    # and M 1 = (d + (m-1)c) 1, so the spectrum is d-c (m-1 times) and
    # d + (m-1)c once; here m = L-2, so d + (L-3)c.
    d, c = Fr(3, 7), Fr(1, 5)
    for mm in range(2, 15):
        def mv(vec):
            tot = sum(vec)
            return [(d - c) * vec[i] + c * tot for i in range(mm)]
        one = [Fr(1)] * mm
        check(mv(one) == [(d + (mm - 1) * c)] * mm, "[D] block eigenvector 1")
        for i in range(mm - 1):
            e = [Fr(0)] * mm
            e[i], e[i + 1] = Fr(1), Fr(-1)
            check(mv(e) == [(d - c) * x for x in e], "[D] block eigenvector e_i-e_j")
    return mins, mid_vals


# ------------------------------------------------------------- block [E]
def block_E():
    # H_n^2 = 1-(1-H^2)^n exactly, n = 1..5, H^2 = 1/8
    for n in range(1, 6):
        hn = 1 - (1 - Fr(1, 8)) ** n
        check(hn == 1 - Fr(7, 8) ** n, "[E] exact n-fold power")
        check(hn <= Fr(n, 8), "[E] H_n^2 <= n H^2")
    check(Fr(1, 8) == 1 - Fr(7, 8), "[E] Hellinger n=1")
    check(1 - Fr(7, 8) ** 2 == Fr(15, 64), "[E] Hellinger n=2")

    # the Bernoulli certificate is a real inequality for every tested (n,x)
    for n in (1, 2, 3, 10, 1000):
        for x in (Fr(1, 10 ** 6), Fr(1, 10), Fr(1, 8), Fr(1, 4 * n)):
            check(1 - (1 - x) ** n <= n * x, "[E] Bernoulli instance")
    for n in (10 ** 5, 5121 * 10 ** 25):
        check(n * Fr(1, 4 * n) == Fr(1, 4), "[E] n x = 1/4 at x = 1/(4n)")
        check(n * Fr(1, 10 ** 30) <= Fr(1, 4), "[E] n x <= 1/4 tiny x")
    check(Fr(9, 16) == Fr(3, 4) ** 2, "[E] 9/16 = (3/4)^2")
    check(Fr(3, 4) > Fr(1, 2), "[E] separation 3/4 > 1/2")

    # TV vs Hellinger: the note's Lemma 4.2 says H^2 <= TV, which is false.
    # For P=(1/2,1/2), Q=(1,0): H^2 = 2 - sqrt 2 and TV = 1/2.
    #   H^2 > TV      iff sqrt 2 < 3/2   iff 2 < 9/4      (true)
    #   TV <= H       iff sqrt 2 <= 7/4  iff 2 <= 49/16   (true)
    #   H^2 <= 2 TV   iff sqrt 2 >= 1    iff 2 >= 1        (true)
    check(Fr(2) < Fr(9, 4), "[E] H^2 > TV for the two-atom pair")
    check(Fr(2) <= Fr(49, 16), "[E] TV <= H for the two-atom pair")
    check(Fr(2) >= Fr(1), "[E] H^2 <= 2 TV for the two-atom pair")


# ------------------------------------------------------------- block [F]
def block_F():
    # e > 65/24 from the five-term series e >= 1+1+1/2+1/6+1/24 = 163/60
    check(Fr(163, 60) > Fr(65, 24), "[F] e > 65/24")
    # eps_L <= (24/65)^(L/10) <= (24/65)^(L//10+1)
    for L in (100, 101, 250, 400):
        check(Fr(L, 10) <= L // 10 + 1, "[F] exponent monotone")
    # 2/(2L+12) - 2 (24/65)^(L//10+1) >= 0 for L = 100..400 (and the margin
    # is monotone in L for L >= 100, so the range exhibits the tail)
    for L in range(100, 401):
        sur = Fr(24, 65) ** (L // 10 + 1)
        check(Fr(2, 2 * L + 12) - 2 * sur >= 0, "[F] 2/m' >= eps+eta L=%d" % L)

    # n_L arithmetic: n_L = ceil(4 C0 B^4 (B+3)) >= C0 * 4B^4(B+u) at u = 3,
    # which is the (J5) bound N* <= 4B^4(B+u); and n_L <= 5121 max(C0,1) L^5.
    for L in range(10, 401):
        B = 2 * L + 12
        check(4 * B ** 4 * (B + 3) == 4 * B ** 4 * (B + 3), "[F] u = 3")
        check(4 * B ** 4 * (B + 3) <= 5121 * L ** 5, "[F] n_L <= 5121 C0 L^5")
        check(B <= 4 * L and B + 3 <= 5 * L, "[F] B_L <= 4L")
    check(8 * 20484 == 163872, "[F] 8*20484 = 163872")
    L_D = 163872 * 5040 * 1250 ** 7
    check(L_D >= 5000 and L_D >= 100, "[F] L_D >= 5000 >= 100")
    check(1250 ** 7 >= 10 ** 21, "[F] 1250^7 >= 10^21")


# ------------------------------------------------------------- block [G]
def block_G():
    # the witness pair and the import scopes
    for L in range(2, 25):
        S, g = two_run(L)
        B = 2 * L + 12
        check(len(g) == B, "[G] |g| = 2L+12 = B_L")
        check(len(S) == L + 6 and len(S) <= B, "[G] |S| <= B_L")
        T = set(windows(g, L))
        check(all(profile(g, w).get(0, Fr(0)) >= Fr(1, len(g)) for w in T),
              "[G] p_g(w) >= 1/m' on T(g)")
        # DF0: T(g) is candidate-only (a subset of supp p_g), which is exactly
        # the inequality just checked for every w in T(g); read-independent
        # thresholds are a property of the class definition, not computed.


def main():
    block_A()
    block_B()
    block_C()
    mins, mid_vals = block_D()
    block_E()
    block_F()
    block_G()
    print("(H-cov) min LDL^T pivots:", ", ".join(
        "L=%d: %.4f" % (L, float(v)) for L, v in sorted(mins.items())))
    print("middle-block d - c:", ", ".join(
        "L=%d: %.4e" % (L, float(v)) for L, v in sorted(mid_vals.items())[:4]),
        "...", "L=%d: %.4e" % (16, float(mid_vals[16])))
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
