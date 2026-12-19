#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-o7-quant-506.md (#506, M2, O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision.  Prints an exact check count and OK.

Blocks
  [A] exact arithmetic certificates for the trace obstruction:
      2001^1000 < 2*2000^1000 and 24*(103/100)*20000 < 2^20;
  [B] the L = 4 two-run covariance computed directly from the read law:
      spectrum means agree with the a_d formula, M_g is symmetric PSD,
      the exact LDL^T pivots of M_g/eta_L^2 - I/(24L) are positive, and
      the trace average is at least that constant;
  [C] exact toy checks for the concentration lower bound, the sharpness
      example Z=0, Z'=1/100, and the quantile criterion with its
      not-attained convention.
"""

from fractions import Fraction as Fr
from itertools import product
from math import comb

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + msg)


def binom_pmf(m, p):
    q = 1 - p
    return [Fr(comb(m, k)) * p**k * q ** (m - k) for k in range(m + 1)]


def conv(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def P_d(L, d):
    return conv(binom_pmf(L - d, Fr(1, 20)), binom_pmf(d, Fr(59, 60)))


def a_d(L, d):
    K = L // 25
    P = P_d(L, d)
    return sum(
        (Fr(-1) ** (k - K - 1)) * Fr(1, 59 ** (k - K - 1)) * P[k]
        for k in range(K + 1, L + 1)
    )


def spectrum_counts(word, L):
    h = len(word)
    counts = {}
    for i in range(h):
        w = "".join(word[(i + t) % h] for t in range(L))
        counts[w] = counts.get(w, 0) + 1
    return counts


def two_run(L):
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    return S, g


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def ldl_pivots(mat):
    """Exact LDL^T pivots of a symmetric rational matrix (no row swaps)."""
    n = len(mat)
    A = [row[:] for row in mat]
    piv = []
    for i in range(n):
        p = A[i][i]
        piv.append(p)
        if p == 0:
            for j in range(i + 1, n):
                if A[i][j] != 0:
                    raise SystemExit("FAIL: zero pivot with nonzero residual")
            continue
        for j in range(i + 1, n):
            f = A[j][i] / p
            for k in range(i, n):
                A[j][k] -= f * A[i][k]
    return piv


# ---------------------------------------------------------------- [A]
def block_A():
    # 2^(1/1000) > 2001/2000.
    check(pow(2001, 1000) < 2 * pow(2000, 1000), "[A] 2^(1/1000) > 2001/2000")
    # 24*(103/100)*20000 < 2^20.
    check(24 * 103 * 20000 < 100 * pow(2, 20), "[A] base inequality")
    # The monotonicity step: (2001/2000)*(20000/20001) > 1.
    check(2001 * 20000 > 2000 * 20001, "[A] monotonicity telescope")


# ---------------------------------------------------------------- [B]
def block_B():
    L = 4
    K = L // 25
    S, g = two_run(L)
    cg = spectrum_counts(g, L)
    W = sorted(cg)
    hg = len(g)
    eta2 = Fr(59, 56) ** (2 * L) * Fr(1, 59 ** (2 * (K + 1)))

    # Exact read law over all 4^L reads.
    letters = "ACGT"
    reads = list(product(letters, repeat=L))
    Kmat = lambda x, y: Fr(19, 20) if x == y else Fr(1, 60)

    def f(w, Y):
        k = hamming(Y, w)
        if k <= K:
            return Fr(0)
        j = k - K - 1
        return Fr(-1) ** j * Fr(1, 59**j)

    prob = {}
    for Y in reads:
        p = Fr(0)
        for v, cnt in cg.items():
            q = Fr(cnt, hg)
            for x, y in zip(Y, v):
                q *= Kmat(x, y)
            p += q
        prob[Y] = p
    check(sum(prob.values()) == 1, "[B] read law normalised")

    phi_brute = {}
    for w in W:
        phi_brute[w] = sum(prob[Y] * f(w, Y) for Y in reads)

    # The a_d formula must reproduce the same means.
    a = [a_d(L, d) for d in range(L + 1)]
    for w in W:
        phi_formula = sum(
            Fr(cnt, hg) * a[hamming(v, w)] for v, cnt in cg.items()
        )
        check(phi_formula == phi_brute[w], f"[B] mean formula {w}")

    M = {}
    for w in W:
        for wp in W:
            sec = sum(prob[Y] * f(w, Y) * f(wp, Y) for Y in reads)
            M[(w, wp)] = sec - phi_brute[w] * phi_brute[wp]
    for w in W:
        for wp in W:
            check(M[(w, wp)] == M[(wp, w)], f"[B] symmetry {w},{wp}")
        check(M[(w, w)] >= 0, f"[B] variance nonnegative {w}")

    c = Fr(1, 24 * L)
    mat = [[M[(w, wp)] / eta2 - (c if w == wp else 0) for wp in W] for w in W]
    piv = ldl_pivots(mat)
    for i, p in enumerate(piv):
        check(p > 0, f"[B] H-cov pivot {i}")

    trace = sum(M[(w, w)] for w in W) / eta2
    check(trace / len(W) >= c, "[B] trace average above H-cov constant")
    T = Fr(comb(L, K + 1)) * Fr(1, 20) ** (K + 1) * Fr(19, 20) ** (L - K - 1)
    check(T > 0, "[B] T positive")


# ---------------------------------------------------------------- [C]
def cdf(law, t):
    return sum((p for v, p in law.items() if v <= t), Fr(0))


def upper(law, t):
    return sum((p for v, p in law.items() if v >= t), Fr(0))


def window_mass(law, t, delta):
    return sum((p for v, p in law.items() if t <= v <= t + delta), Fr(0))


def u_g(law, b):
    vals = sorted(law)
    ok = [v for v in vals if upper(law, v) >= b]
    return max(ok) if ok else min(vals) - 1


def v_S(law, b):
    vals = sorted(law)
    ok = [v for v in vals if upper(law, v) <= b]
    return min(ok) if ok else max(vals) + 1


def has_witness(g, S):
    vals = sorted(set(g) | set(S))
    vals += [min(vals) - 1, max(vals) + 1]
    return any(upper(g, v) >= Fr(7, 8) and upper(S, v) <= Fr(1, 8) for v in vals)


def block_C():
    # Concentration lower bound: Z = 0 w.p. 1-A, Z = 1 w.p. A, A = 1/100.
    A = Fr(1, 100)
    law = {Fr(0): 1 - A, Fr(1): A}
    Eabs = sum(abs(v) * p for v, p in law.items())
    check(Eabs == A, "[C] toy first moment")
    check(window_mass(law, Fr(0), 4 * A) >= Fr(1, 2), "[C] Psi(4A) >= 1/2")

    # Sharpness: Z = 0, Z' = delta.
    delta = Fr(1, 100)
    Z = {Fr(0): Fr(1)}
    Zp = {delta: Fr(1)}
    check(window_mass(Z, Fr(0), delta) == 1, "[C] sharpness window mass")
    check(sum(abs(v - w) * p * q for v, p in Z.items() for w, q in Zp.items())
          == delta, "[C] sharpness first moment")

    # Quantile criterion, with the not-attained convention.
    g1 = {Fr(0): Fr(1, 2), Fr(1): Fr(1, 2)}
    S1 = {Fr(0): Fr(1, 2), Fr(2): Fr(1, 2)}
    check(not has_witness(g1, S1), "[C] toy no witness")
    check(u_g(g1, Fr(7, 8)) < v_S(S1, Fr(1, 8)), "[C] toy no-witness quantiles")

    g2 = {Fr(1): Fr(1)}
    S2 = {Fr(0): Fr(1)}
    check(has_witness(g2, S2), "[C] toy witness")
    check(u_g(g2, Fr(7, 8)) >= v_S(S2, Fr(1, 8)), "[C] toy witness quantiles")


def main():
    block_A()
    block_B()
    block_C()
    print(f"OK ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
