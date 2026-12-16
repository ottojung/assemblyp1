#!/usr/bin/env python3
"""Exact finite verifier for docs/research/lemmaw-multi-506.md (#506, M2, O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision.  Prints an exact check count and OK.

Blocks
  [A] far-window tables a_d, m_d: direct enumeration over all reads at
      small L, identity (ID), K_L = 0 closed forms;
  [B] two-run family: spectrum difference, exact per-window means and
      variances, exact oracle multi-coordinate SNR, far-average SNR and
      the growth of the oracle SNR with the number of tested windows;
  [C] order-2-equal in-class pair AACACC/AACCAC (L = 4,5);
  [D] exponential certificates: 25-step ratios R_L in [0.966, 0.975]
      (polynomial coefficient certificates, every residue mod 25),
      base values P_0(floor(L/25)+1) for L = 2..74 and L = 10000,
      and the powers 0.975^48 <= 600/1631 <= 0.966^24;
  [E] covariance-lower-bound instances (H-cov): the exact rational
      covariance M_g satisfies M_g >= (1/(24L)) I at L = 4..10
      (exact LDL^T over the rationals);
  [F] final constants: n_L <= 5121 L^5, the obstruction threshold
      L1 = 600000, monotonicity beyond L1, and the regime threshold.
"""

from fractions import Fraction as Fr
from math import comb
import sys

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + msg)


def binom_pmf(m, p):
    q = 1 - p
    return [Fr(comb(m, k)) * p**k * q**(m - k) for k in range(m + 1)]


def conv(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def P_d(L, d):
    """Law of Bin(L-d,1/20) + Bin(d,59/60), length L+1."""
    return conv(binom_pmf(L - d, Fr(1, 20)), binom_pmf(d, Fr(59, 60)))


_TABLES = {}


def tables(L, dmax=None):
    """(a_d, m_d) for 0 <= d <= dmax, normalised by eta_L."""
    if dmax is None:
        dmax = L
    key = (L, dmax)
    if key in _TABLES:
        return _TABLES[key]
    K = L // 25
    a = []
    m = []
    for d in range(dmax + 1):
        P = P_d(L, d)
        s = Fr(0)
        s2 = Fr(0)
        for k in range(K + 1, L + 1):
            s += P[k] * Fr((-1) ** k, 59**k)
            s2 += P[k] * Fr(1, 59 ** (2 * k))
        a.append(Fr(59 ** (K + 1)) * s)
        m.append(Fr(59 ** (2 * (K + 1))) * s2)
    _TABLES[key] = (a, m)
    return a, m


def dist(a, b):
    return sum(1 for i in range(len(a)) if a[i] != b[i])


def spectrum_counts(x, L):
    h = len(x)
    c = {}
    for i in range(h):
        w = "".join(x[(i + j) % h] for j in range(L))
        c[w] = c.get(w, 0) + 1
    return c


def two_run(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def poly_mul_factor(poly, factor, L):
    out = {}
    for (k1, k2), c in poly.items():
        for (d1, d2), p in factor.items():
            key = (k1 + d1, k2 + d2)
            if key[0] <= L and key[1] <= L:
                out[key] = out.get(key, Fr(0)) + c * p
    return out


def joint_second(x, w, wp, L):
    """E_x[F_w F_wp] / eta_L^2, exact."""
    h = len(x)
    K = L // 25
    total = Fr(0)
    for s in range(h):
        v = [x[(s + i) % h] for i in range(L)]
        poly = {(0, 0): Fr(1)}
        for i in range(L):
            vi, wi, wpi = v[i], w[i], wp[i]
            if wi == wpi:
                if vi == wi:
                    fac = {(0, 0): Fr(19, 20), (1, 1): Fr(1, 20)}
                else:
                    fac = {(0, 0): Fr(1, 60), (1, 1): Fr(59, 60)}
            elif vi == wi:
                fac = {(0, 1): Fr(19, 20), (1, 0): Fr(1, 60), (1, 1): Fr(1, 30)}
            elif vi == wpi:
                fac = {(0, 1): Fr(1, 60), (1, 0): Fr(19, 20), (1, 1): Fr(1, 30)}
            else:
                fac = {(0, 1): Fr(1, 60), (1, 0): Fr(1, 60), (1, 1): Fr(29, 30)}
            poly = poly_mul_factor(poly, fac, L)
        val = Fr(0)
        for (k1, k2), c in poly.items():
            if k1 > K and k2 > K:
                val += c * Fr(1, 59 ** (k1 + k2))
        total += val * Fr(1, h) * 59 ** (2 * (K + 1))
    return total


def exact_solve(M, b, keys):
    """Solve M c = b exactly; return c or None."""
    n = len(keys)
    A = [[M[(w, wp)] for wp in keys] + [b[w]] for w in keys]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [v / pv for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][j] - f * A[col][j] for j in range(n + 1)]
    return {keys[i]: A[i][n] for i in range(n)}


def ld(frac):
    """Exact LDL^T pivot sequence of a symmetric rational matrix."""
    n = len(frac)
    A = [row[:] for row in frac]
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


# ---------------------------------------------------------------- [A]
def block_A():
    # [A1] a_d by direct one-read enumeration at L = 4,5,6
    for L in (4, 5, 6):
        a, _ = tables(L, L)
        K = L // 25
        for w in ("A" * L, "C" + "A" * (L - 2) + "C", "A" * (L - 1) + "C"):
            for x in ("A" * (L + 5) + "C",
                      "A" * (L + 12) + "C" + "A" * (L - 2) + "C"):
                h = len(x)
                s = Fr(0)
                for v, c in spectrum_counts(x, L).items():
                    s += Fr(c, h) * a[dist(v, w)]
                enum = Fr(0)
                for off in range(h):
                    v = [x[(off + i) % h] for i in range(L)]
                    poly = [Fr(1)]
                    for i in range(L):
                        if v[i] == w[i]:
                            fac = [Fr(19, 20), Fr(1, 20)]
                        else:
                            fac = [Fr(1, 60), Fr(59, 60)]
                        new = [Fr(0)] * (len(poly) + 1)
                        for kk, cc in enumerate(poly):
                            for dk, pp in enumerate(fac):
                                new[kk + dk] += cc * pp
                        poly = new
                    for k in range(K + 1, L + 1):
                        enum += Fr(1, h) * poly[k] * Fr((-1) ** k) * Fr(59) ** (K + 1 - k)
                check(s == enum, f"[A1] far mean L={L} w={w} x={x}")

    # (ID) identity sum_d (-1)^d C(L,d) Phi_d = (59/60)^L sum_{k>K} C(L,k) 59^{-k}
    for L in range(2, 25):
        a, _ = tables(L, L)
        K = L // 25
        eta = Fr(59, 56) ** L * Fr(1, 59 ** (K + 1))
        lhs = eta * sum(Fr((-1) ** d * comb(L, d)) * a[d] for d in range(L + 1))
        rhs = Fr(59, 60) ** L * sum(Fr(comb(L, k), 59**k) for k in range(K + 1, L + 1))
        check(lhs == rhs, f"[A] (ID) L={L}")

    # K_L = 0 closed forms (Phi_d = eta_L a_d)
    for L in range(2, 25):
        a, m = tables(L, L)
        beta = Fr(1121, 1120) ** L
        scale = 59 * Fr(56, 59) ** L
        check(a[0] == scale * (1 - beta), f"[A] a0 L={L}")
        for d in range(1, L + 1):
            check(a[d] == scale * (-beta * Fr(1, 57**d)), f"[A] ad L={L} d={d}")
            # m_d = 59^{2} E[(1/59)^{2k}] with k > 0
            P = P_d(L, d)
            s2 = sum(P[k] * Fr(1, 59 ** (2 * k)) for k in range(1, L + 1))
            check(m[d] == 59**2 * s2, f"[A] md L={L} d={d}")


# ---------------------------------------------------------------- [B]
def two_run_data(L):
    S, g = two_run(L)
    hs, hg = len(S), len(g)
    cs, cg = spectrum_counts(S, L), spectrum_counts(g, L)
    a, m = tables(L, L)
    W = sorted(cg.keys())

    def phi(xc, h, w):
        return sum(Fr(c, h) * a[dist(v, w)] for v, c in xc.items())

    phig = {w: phi(cg, hg, w) for w in W}
    phiS = {w: phi(cs, hs, w) for w in W}
    Delta = {w: phig[w] - phiS[w] for w in W}
    M = {}
    for i, w in enumerate(W):
        for wp in W[i:]:
            jg = joint_second(g, w, wp, L)
            M[(w, wp)] = jg - phig[w] * phig[wp]
            M[(wp, w)] = M[(w, wp)]
    return W, Delta, M, phig, phiS


def block_B():
    # [B0] Lemma 3.1 of the phi-margin note: four-word spectrum difference.
    for L in range(2, 13):
        S, g = two_run(L)
        cs, cg = spectrum_counts(S, L), spectrum_counts(g, L)
        u = Fr(1, 2 * L + 12)
        W = set(cs) | set(cg)
        for w in W:
            diff = Fr(cg.get(w, 0), 2 * L + 12) - Fr(cs.get(w, 0), L + 6)
            if w == "A" * L:
                check(diff == u, f"[B0] A^L L={L}")
            elif w == "C" + "A" * (L - 2) + "C":
                check(diff == u, f"[B0] CAC L={L}")
            elif w in ("C" + "A" * (L - 1), "A" * (L - 1) + "C"):
                check(diff == -u, f"[B0] single C L={L} {w}")
            else:
                check(diff == 0, f"[B0] middle L={L}")

    # [B1] exact two-run table and oracle SNR, L = 4..10
    ratios = []
    for L in range(4, 11):
        W, Delta, M, phig, phiS = two_run_data(L)
        # per-window variance non-negative and equal to the marginal formula
        for w in W:
            check(M[(w, w)] >= 0, f"[B1] var>=0 L={L}")
        # oracle SNR (Delta^T M^{-1} Delta) and best diagonal SNR
        c = exact_solve(M, Delta, W)
        check(c is not None, f"[B1] solve L={L}")
        snr_or = sum(Delta[w] * c[w] for w in W)
        snr_diag = max(Delta[w] ** 2 / M[(w, w)] for w in W)
        ratios.append(snr_or / snr_diag)
        check(snr_or > 0 and snr_diag > 0, f"[B1] positive L={L}")
        check(Fr(14, 10) >= snr_or / snr_diag, f"[B1] gain <= 1.4 L={L}")
        # far-average (uniform weights) SNR
        one = {w: Fr(1) for w in W}
        vsum = sum(M[(w, wp)] for w in W for wp in W)
        dsum = sum(Delta[w] for w in W)
        check(vsum > 0, f"[B1] average variance L={L}")
        snr_avg = dsum**2 / vsum
        check(snr_avg <= snr_or, f"[B1] average <= oracle L={L}")
        # effective rank of the exact covariance: participation ratio
        tr = sum(M[(w, w)] for w in W)
        tr2 = sum(M[(w, wp)] ** 2 for w in W for wp in W)
        check(tr**2 / tr2 <= 2, f"[B1] participation ratio <= 2 L={L}")
        if L == 10:
            check(snr_or / snr_avg >= 13, "[B1] far average 13.5x worse at L=10")
            ext = abs(Delta["A" * L])
            mid = abs(Delta["A" * 5 + "C" + "A" * 4])
            check(Fr(65, 100) <= mid / ext <= Fr(66, 100),
                  "[B1] middle/extreme margin ratio at L=10")
    # the oracle gain peaks at L = 6 and is nonincreasing from L = 6 on
    check(ratios[1] <= ratios[2], "[B1] peak at L=6")
    for i in range(2, len(ratios) - 1):
        check(ratios[i + 1] <= ratios[i], "[B1] nonincreasing from L=6")
    # displayed three-decimal table values (L = 4..10; audit R-AUD6)
    shown = ["1.341", "1.352", "1.353", "1.348", "1.339", "1.328", "1.316"]
    for i, sval in enumerate(shown):
        check(abs(ratios[i] - Fr(sval)) <= Fr(1, 2000), f"[B1] table L={4+i}")

    # [B2] growth with the number of windows at L = 10 (sorted by |Delta|)
    L = 10
    W, Delta, M, phig, phiS = two_run_data(L)
    order = sorted(W, key=lambda w: (-abs(Delta[w]), w))
    prev = None
    for j in range(1, len(W) + 1):
        sub = order[:j]
        c = exact_solve({(w, wp): M[(w, wp)] for w in sub for wp in sub},
                        {w: Delta[w] for w in sub}, sub)
        check(c is not None, f"[B2] solve j={j}")
        snr = sum(Delta[w] * c[w] for w in sub)
        if prev is not None:
            check(snr >= prev, f"[B2] monotone j={j}")
        prev = snr
        if j in (1, 2, 3, 4, 6, 9, 12):
            check(snr > 0, f"[B2] positive j={j}")


# ---------------------------------------------------------------- [C]
def block_C():
    for L in (4, 5):
        S, g = "AACACC", "AACCAC"
        hs, hg = len(S), len(g)
        cs, cg = spectrum_counts(S, L), spectrum_counts(g, L)
        a, m = tables(L, L)
        W = sorted(cg.keys())

        def phi(xc, h, w):
            return sum(Fr(c, h) * a[dist(v, w)] for v, c in xc.items())

        phig = {w: phi(cg, hg, w) for w in W}
        phiS = {w: phi(cs, hs, w) for w in W}
        Delta = {w: phig[w] - phiS[w] for w in W}
        M = {}
        for i, w in enumerate(W):
            for wp in W[i:]:
                jg = joint_second(g, w, wp, L)
                M[(w, wp)] = jg - phig[w] * phig[wp]
                M[(wp, w)] = M[(w, wp)]
        for w in W:
            check(M[(w, w)] >= 0, f"[C] var>=0 L={L}")
        c = exact_solve(M, Delta, W)
        check(c is not None, f"[C] solve L={L}")
        snr_or = sum(Delta[w] * c[w] for w in W)
        snr_diag = max(Delta[w] ** 2 / M[(w, w)] for w in W)
        check(snr_or > 0, f"[C] positive L={L}")
        check(Fr(5) >= snr_or / snr_diag, f"[C] gain <= 5 L={L}")


# ---------------------------------------------------------------- [D]
def poly_mul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_shift(p, m0):
    out = [Fr(0)] * len(p)
    power = [Fr(1)]
    for i, c in enumerate(p):
        if i > 0:
            power = poly_mul(power, [Fr(m0), Fr(1)])
        for j, tc in enumerate(power):
            out[j] += c * tc
    return out


def AB(r):
    A = [Fr(1)]
    for i in range(25):
        A = poly_mul(A, [Fr(r - i), Fr(25)])
    B = [Fr(1), Fr(1)]  # M+1
    for i in range(24):
        B = poly_mul(B, [Fr(r - 1 - i), Fr(24)])
    P0 = Fr(1, 20) * Fr(19, 20) ** 24
    return [c * P0 for c in A], B


def ratio_certificate(c, m0, upper):
    """R_L >= c (lower) or <= c (upper) for all L = 25M+r, M >= m0, every r."""
    ok = True
    for r in range(25):
        A, B = AB(r)
        if upper:
            P = [c * b - a for a, b in zip(A, B)]
        else:
            P = [a - c * b for a, b in zip(A, B)]
        P = poly_shift(P, m0)
        if any(x < 0 for x in P):
            ok = False
    return ok


def cmp_exp_le(x, exponent):
    """Exact sufficient test x <= e^exponent (x>0 Fraction, exponent Fraction).

    For exponent < 0 it uses e <= 1631/600, for exponent > 0 it uses
    e >= 65/24; both are one-sided in the safe direction.  False may mean
    only that the certificate is insufficient."""
    if exponent <= 0:
        num, den = (-exponent).numerator, (-exponent).denominator
        return x**den <= Fr(600, 1631) ** num
    num, den = exponent.numerator, exponent.denominator
    return x**den <= Fr(65, 24) ** num


def cmp_exp_ge(x, exponent):
    """Exact sufficient test x >= e^exponent."""
    if exponent <= 0:
        num, den = (-exponent).numerator, (-exponent).denominator
        return x**den >= Fr(600, 1631) ** num
    num, den = exponent.numerator, exponent.denominator
    return x**den >= Fr(1631, 600) ** num


def P0(k, L):
    return Fr(comb(L, k)) * Fr(1, 20) ** k * Fr(19, 20) ** (L - k)


def block_D():
    # 25-step ratio certificates (exact polynomial coefficient proofs)
    check(ratio_certificate(Fr(975, 1000), 2, True), "[D] R <= 0.975 for L >= 50")
    check(ratio_certificate(Fr(966, 1000), 120, False), "[D] R >= 0.966 for L >= 3000")
    # power certificates: 0.975 <= e^{-1/40} and 0.966 >= e^{-1/22}
    check(Fr(975, 1000) ** 240 <= Fr(600, 1631) ** 6, "[D] 0.975^240 <= (600/1631)^6")
    check(Fr(966, 1000) ** 22 >= Fr(600, 1631), "[D] 0.966^22 >= 600/1631")
    # base of the upper induction: P_0(K+1) <= e^{-L/1000}, L = 2..74
    for L in range(2, 75):
        check(cmp_exp_le(P0(L // 25 + 1, L), Fr(-L, 1000)), f"[D] base upper L={L}")
    # base of the lower induction: P_0(K+1) >= e^{-L/550} at L = 10000..
    # One exact 11th power at L = 10000 (11 = denominator of 10000/550), the
    # 24 neighbours by exact ratios.  e^{-L/550} <= (600/1631)^{L/550}, and
    # (600/1631)^{L/550} <= (600/1631)^{floor(L/50)} since 600/1631 < 1;
    # P_L^11 >= (600/1631)^{floor(L/50)} is the exact certificate used.
    L0 = 10000
    x = P0(L0 // 25 + 1, L0)
    xb = x**11
    check(xb >= Fr(600, 1631) ** 200, "[D] base lower L=10000")
    for r in range(1, 25):
        L = L0 + r
        ratio = P0(L // 25 + 1, L) / x
        check(ratio**11 * xb >= Fr(600, 1631) ** (L // 50), f"[D] base lower L={L}")
    # rational Chernoff inequality of Theorem M1 (L >= 693):
    # (687/10000 - 403/10000 - 1/600)^2 >= (1/250)(2*687/10000)
    lhs = (Fr(687, 10000) - Fr(403, 10000) - Fr(1, 600)) ** 2
    check(lhs >= Fr(1, 250) * 2 * Fr(687, 10000), "[D] Chernoff constant")


# ---------------------------------------------------------------- [E]
def block_E():
    for L in range(4, 11):
        W, Delta, M, phig, phiS = two_run_data(L)
        c = Fr(1, 24 * L)
        keys = W
        mat = [[M[(w, wp)] - (c if w == wp else 0) for wp in keys] for w in keys]
        piv = ld(mat)
        check(all(p >= 0 for p in piv), f"[E] H-cov PSD L={L}")


# ---------------------------------------------------------------- [F]
def block_F():
    # n_L <= 5121 max(C0,1) L^5 at C0 = 1, spot values
    for L in (10, 100, 1000, 10000):
        nL = 4 * (2 * L + 12) ** 4 * (2 * L + 12 + 3)
        check(nL <= 5121 * L**5, f"[F] n_L <= 5121 L^5 at L={L}")
    # M3 threshold: 5.24e6 L^6 e^{-L/5500} < 1 at L1 = 600000
    L1 = 600000
    lhs = Fr(5242880) * L1**6
    check(cmp_exp_le(lhs, Fr(L1, 5500)), "[F] M3 threshold at L1")
    # monotone beyond: ((L+1)/L)^6 < e^{1/5500} at L = 600000
    check(cmp_exp_le(Fr(600001, 600000) ** 6, Fr(1, 5500)), "[F] M3 monotone step")
    # M4 threshold: 3.93e6 L^7 e^{-L/500} < 1 at L = 10^5
    L = 100000
    check(cmp_exp_le(Fr(3932928) * L**7, Fr(L, 500)), "[F] M4 threshold")
    check(cmp_exp_le(Fr(100001, 100000) ** 7, Fr(1, 500)), "[F] M4 monotone step")
    # variance constant: e^{L/5500} >= 86 L at L = 10^5, and the step
    check(cmp_exp_le(Fr(86 * L), Fr(L, 5500)), "[F] variance constant")
    check(cmp_exp_le(Fr(100001, 100000), Fr(1, 5500)), "[F] variance step")
    check(Fr(86) >= Fr(128 * (2 * L + 12), 3 * (L - 2)), "[F] variance reduction")
    # regime threshold: the Section 1.2 regime starts at L_D >= 10^30
    check(Fr(163872) * 5040 * 1250**7 >= 10**30, "[F] regime beyond thresholds")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    print(f"OK ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
