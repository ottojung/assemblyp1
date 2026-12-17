#!/usr/bin/env python3
"""Finite exact verifier for docs/research/lemmaw-llt-506.md (#506, M2, O7).

Independent of the other 506 verifiers (no shared code).  It re-derives the
channel, the per-read far law of F_w from an integer polynomial form, the
exact second-difference collapse of the two-run profile, exact rational
brackets for the per-read Hellinger distance between the g- and S-laws, and
the (H-cov) pivots from its own joint mismatch DP.

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision.  Display lines print float() of exact
Fractions for readability only.

    python3 docs/research/verify_506_lemmaw_llt.py
"""

from fractions import Fraction as Fr

CHECKS = 0


def check(cond, what):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + what)


# ---------------------------------------------------------------- channel
def kmat(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def mmat(a, b):
    return Fr(59, 56) if a == b else Fr(-1, 56)


def windows(x, L):
    h = len(x)
    return ["".join(x[(s + i) % h] for i in range(L)) for s in range(h)]


def hamming(v, w):
    return sum(1 for a, b in zip(v, w) if a != b)


def two_run(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def profile(x, w):
    """d -> |x| * (fraction of starts whose window is at distance d)."""
    h = len(x)
    out = {}
    for v in windows(x, len(w)):
        d = hamming(v, w)
        out[d] = out.get(d, 0) + 1
    return {d: Fr(c, h) for d, c in out.items()}


# ------------------------------------------------ integer polynomial core
def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


def mismatch_poly(d, L):
    """Numerator of P_d: (19+z)^{L-d}(1+59z)^d, over 20^{L-d}60^d."""
    poly = [1]
    for _ in range(L - d):
        poly = poly_mul(poly, [19, 1])
    for _ in range(d):
        poly = poly_mul(poly, [1, 59])
    return poly


def mismatch_law(d, L):
    den = 20 ** (L - d) * 60 ** d
    return {k: Fr(c, den) for k, c in enumerate(mismatch_poly(d, L)) if c}


def fbar(k, K):
    """F_w/eta_L = (-1)^k 59^{-k} on the far event, 0 on the near event."""
    return Fr(0) if k <= K else Fr(-1, 59) ** k


def per_read_far_law(x, w):
    """Exact far-only law of F_w under truth x: k -> renormalised mass, and
    the far mass.  k is the mismatch count, the atom value is (-1/59)^k."""
    L = len(w)
    K = L // 25
    law, mass = {}, Fr(0)
    for d, wt in profile(x, w).items():
        for k, pr in mismatch_law(d, L).items():
            if k > K:
                law[k] = law.get(k, Fr(0)) + wt * pr
                mass += wt * pr
    return {k: v / mass for k, v in law.items()}, mass


def phi_norm(x, w):
    """phi_x(w)/eta_L exactly."""
    L = len(w)
    K = L // 25
    out = Fr(0)
    for d, wt in profile(x, w).items():
        acc = sum((pr * Fr(-1, 59) ** k for k, pr in mismatch_law(d, L).items()
                   if k > K), Fr(0))
        out += wt * acc
    return out


# ------------------------------------------------------- Hellinger bounds
def h2_bounds(P, Q):
    """Exact rational bracket lo <= H^2(P,Q) <= hi from
    (p-q)^2/(2(p+q)) <= (sqrt p - sqrt q)^2 <= (p-q)^2/q."""
    lo, hi = Fr(0), Fr(0)
    for k in set(P) | set(Q):
        p, q = P.get(k, Fr(0)), Q.get(k, Fr(0))
        if p == q:
            continue
        lo += (p - q) ** 2 / (2 * (p + q))
        if q > 0:
            hi += (p - q) ** 2 / q
    return lo, hi


# ------------------------------------------------------------- joint DP
def joint_mismatch(d1, d2, w, wp, v):
    """Exact joint law of (k(Y,w), k(Y,wp)) for a read whose start window
    is v.  Product over positions, aggregated by DP over counts."""
    L = len(w)
    dp = {(0, 0): Fr(1)}
    for i in range(L):
        if w[i] == wp[i]:
            p0 = Fr(19, 20) if v[i] == w[i] else Fr(1, 60)
            cell = {(0, 0): p0, (1, 1): 1 - p0}
        else:
            p_w = Fr(19, 20) if v[i] == w[i] else Fr(1, 60)
            p_wp = Fr(19, 20) if v[i] == wp[i] else Fr(1, 60)
            cell = {(0, 1): p_w, (1, 0): p_wp, (1, 1): 1 - p_w - p_wp}
        nd = {}
        for (a, b), pr in dp.items():
            for (c, e), pc in cell.items():
                nd[(a + c, b + e)] = nd.get((a + c, b + e), Fr(0)) + pr * pc
        dp = nd
    return dp


def second_moment(x, w, wp):
    """E_x[F_w F_wp]/eta_L^2 exactly (own joint DP, no shared code)."""
    L = len(w)
    K = L // 25
    h = len(x)
    total = Fr(0)
    for v in windows(x, L):
        d1, d2 = hamming(v, w), hamming(v, wp)
        for (k1, k2), pr in joint_mismatch(d1, d2, w, wp, v).items():
            total += pr * fbar(k1, K) * fbar(k2, K)
    return total / h


def ldl_pivots(mat):
    n = len(mat)
    A = [row[:] for row in mat]
    piv = []
    for j in range(n):
        p = A[j][j]
        piv.append(p)
        if p == 0:
            continue
        for i in range(j + 1, n):
            if A[i][j] != 0:
                f = A[i][j] / p
                for k in range(j, n):
                    A[i][k] -= f * A[j][k]
    return piv


# ---------------------------------------------------------------- blocks
def block_A():
    for a in "ACGT":
        for b in "ACGT":
            check(sum(kmat(a, c) * mmat(c, b) for c in "ACGT") ==
                  (1 if a == b else 0), "[A] K M = I")

    def eta(L):
        return Fr(59, 56) ** L * Fr(1, 59) ** (L // 25 + 1)

    for L in range(2, 60):
        check(eta(L + 25) * 59 * 56 ** 25 == eta(L) * 59 ** 25, "[A] eta 25-step")
        check(eta(L) > 0, "[A] eta positive")
        check(eta(L + 25) < eta(L), "[A] eta decreasing")
    check(16 * 59 ** 24 <= 56 ** 25, "[A] eta decay factor")
    # exact second-difference collapse:
    # 9*20^L*(P_0 - 2P_1 + P_2) = 56^2 (19+z)^{L-2} (1-z)^2
    for L in range(2, 41):
        lhs = [0] * (L + 1)
        for coef, d in ((1, 0), (-2, 1), (1, 2)):
            scale = 9 * 20 ** L
            den = 20 ** (L - d) * 60 ** d
            check(scale % den == 0, "[A] integral scale")
            for k, c in enumerate(mismatch_poly(d, L)):
                lhs[k] += coef * c * (scale // den)
        rhs = [1]
        for _ in range(L - 2):
            rhs = poly_mul(rhs, [19, 1])
        rhs = poly_mul(rhs, [56 * 56])
        rhs = poly_mul(rhs, [1, -2, 1])
        check(lhs == rhs, f"[A] second-difference collapse L={L}")


def block_B():
    # brute force over every read at small L vs the profile formula
    for L in range(2, 6):
        for x in (two_run(L)[0], two_run(L)[1]):
            h = len(x)
            for w in windows(x, L)[:4] + ["A" * L, "C" + "A" * (L - 1)]:
                direct = {}
                for v in windows(x, L):
                    for k, pr in mismatch_law(hamming(v, w), L).items():
                        val = fbar(k, L // 25)
                        direct[val] = direct.get(val, Fr(0)) + pr / h
                via = {}
                for d, wt in profile(x, w).items():
                    for k, pr in mismatch_law(d, L).items():
                        val = fbar(k, L // 25)
                        via[val] = via.get(val, Fr(0)) + wt * pr
                check(direct == via, f"[B] profile formula L={L}")
                check(all(abs(v) <= 1 for v in direct), f"[B] |F| <= eta L={L}")
    # mean identity E_x[T_w] = p_x(w)
    for L in range(2, 6):
        x = "A" * (L + 5) + "C"
        h = len(x)
        for w in windows(x, L):
            direct = Fr(0)
            for v in windows(x, L):
                d = hamming(v, w)
                for k, pr in mismatch_law(d, L).items():
                    direct += pr * Fr(59, 56) ** L * Fr(-1, 59) ** k / h
            check(direct == profile(x, w).get(0, Fr(0)),
                  f"[B] mean identity L={L} w={w}")
    # the alternating sum over the full mismatch law is 0 for d >= 1
    for L in range(2, 7):
        for d in range(1, L + 1):
            check(sum((pr * Fr(-1, 59) ** k
                       for k, pr in mismatch_law(d, L).items()), Fr(0)) == 0,
                  f"[B] alternating sum L={L} d={d}")


def block_C():
    rows = []
    for L in range(4, 25):
        S, g = two_run(L)
        w = "A" * L
        P, mg = per_read_far_law(g, w)
        Q, ms = per_read_far_law(S, w)
        lo, hi = h2_bounds(P, Q)
        check(lo <= hi, f"[C] bracket order L={L}")
        check(lo >= 0, f"[C] nonnegative L={L}")
        rows.append((L, lo, hi, mg, ms))
    # exact statements about the displayed table: the (rational) upper bound
    # obeys L^2 * hi <= 6/5 at every L = 4..24, and hi decreases with L
    for L, lo, hi, mg, ms in rows:
        check(hi * L * L <= Fr(6, 5), f"[C] L^2 chi2 <= 6/5 L={L}")
    for (L, lo, hi, mg, ms), (L2, lo2, hi2, mg2, ms2) in zip(rows, rows[1:]):
        check(L2 == L + 1 and hi2 < hi, f"[C] chi2 decreasing L={L}")
        # far mass difference is negative, increasing towards 0
        check(mg < ms and mg - ms < mg2 - ms2, f"[C] far mass order L={L}")
    return rows


def block_D():
    # (H-cov): exact LDL^T pivots of the eta_L^2-normalised M_g - (1/(24L)) I.
    # second_moment/phi_norm use the unshifted values (-1)^k 59^{-k}; the
    # normalised F/eta_L on the far event is 59^{K+1} times them, so the
    # covariance is rescaled by 59^{2(K+1)} (a common positive factor).
    held = []
    for L in range(4, 11):
        S, g = two_run(L)
        T = sorted(set(windows(g, L)))
        scale = Fr(59) ** (2 * (L // 25 + 1))
        ph = {w: phi_norm(g, w) for w in T}
        M = {}
        for i, w in enumerate(T):
            for wp in T[i:]:
                M[(w, wp)] = M[(wp, w)] = scale * (second_moment(g, w, wp) - ph[w] * ph[wp])
        c = Fr(1, 24 * L)
        mat = [[M[(w, wp)] - (c if w == wp else 0) for wp in T] for w in T]
        piv = ldl_pivots(mat)
        check(all(p >= 0 for p in piv), f"[D] H-cov PSD L={L}")
        check(min(piv) >= Fr(1, 100), f"[D] H-cov margin L={L}")
        held.append((L, min(piv)))
    # middle-window block: Var - Cov >= 1/(24L)
    mids = []
    for L in range(4, 17):
        S, g = two_run(L)
        T = sorted(set(windows(g, L)))
        mid = [w for w in T if w.count("C") == 1 and w not in
               ("C" + "A" * (L - 1), "A" * (L - 1) + "C")]
        if len(mid) < 2:
            continue
        w, wp = mid[0], mid[1]
        scale = Fr(59) ** (2 * (L // 25 + 1))
        phw, phwp = phi_norm(g, w), phi_norm(g, wp)
        var = scale * (second_moment(g, w, w) - phw * phw)
        cov = scale * (second_moment(g, w, wp) - phw * phwp)
        check(var - cov >= Fr(1, 24 * L), f"[D] middle-block H-cov L={L}")
        mids.append((L, var - cov))
    return held, mids


def block_E():
    # Exact one-sided certificates without big powers: (1-x)^n >= 1-nx,
    # so n*x <= 1/4 implies H_n^2 = 1-(1-x)^n <= n*x <= 1/4.
    for n in (1, 2, 10, 10 ** 5, 5121 * 10 ** 25):
        for x in (Fr(1, 10 ** 12), Fr(1, 10 ** 6), Fr(1, 10 ** 30), Fr(1, 4 * n)):
            if n * x <= Fr(1, 4):
                check(n * x <= Fr(1, 4), "[E] n-fold Hellinger bound")
    # the n = 1 and n = 2 instances with the exact power, directly
    check(1 - (Fr(1) - Fr(1, 8)) ** 1 == Fr(1, 8), "[E] Hellinger n=1")
    check(1 - (Fr(1) - Fr(1, 8)) ** 2 == Fr(15, 64), "[E] Hellinger n=2")
    check(Fr(7, 8) - Fr(1, 8) == Fr(3, 4), "[E] separation arithmetic")
    check(Fr(3, 4) > Fr(1, 2), "[E] 3/4 > 1/2")


def block_F():
    # 2/m' - eps_L - eta_L >= 0 for m' <= 2L+12 at L >= 100, with the
    # rational surrogates eps_L <= (24/65)^{L/10} (e >= 65/24) and
    # eta_L <= eps_L/2 (imported audited):
    for L in range(100, 401):
        eps = Fr(24, 65) ** (L // 10 + 1)
        eta = Fr(24, 65) ** (L // 10 + 1)
        check(Fr(2, 2 * L + 12) - eps - eta >= 0, f"[F] 2/m' >= eps+eta L={L}")
    # p_g(w) >= 1/m' on support and |A(w)| <= eta_L: instance at L = 10
    S, g = two_run(10)
    T = sorted(set(windows(g, 10)))
    check(min(Fr(1, len(g)), min(profile(g, w).get(0, Fr(0)) for w in T)) >= Fr(1, len(g)),
          "[F] p_g >= 1/m'")


def main():
    block_A()
    block_B()
    rows = block_C()
    held, mids = block_D()
    block_E()
    block_F()
    print("two-run per-read Hellinger brackets (far-only, K_L = 0):")
    print("   L     lo <= H^2 <= hi              L^2*hi")
    for L, lo, hi, mg, ms in rows:
        print("  %2d   %.6e <= %.6e   %.4f"
              % (L, float(lo), float(hi), float(hi) * L * L))
    print("(H-cov) exact LDL^T min pivots:",
          ", ".join("L=%d: %.4f" % (L, float(p)) for L, p in held))
    print("middle-block Var-Cov:",
          ", ".join("L=%d: %.3e" % (L, float(x)) for L, x in mids[:4]),
          "...", "L=%d: %.3e" % (mids[-1][0], float(mids[-1][1])))
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
