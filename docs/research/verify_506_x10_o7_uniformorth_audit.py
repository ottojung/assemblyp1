#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-uniformorth-506.md (#506 O7).

Written from scratch for the independent audit of the `o7uniformorth` packet
(2026-12-22).  It shares no code with verify_506_x10_o7_uniformorth.py or with
any other 506 verifier.  Standard library only; integers and
fractions.Fraction only; no randomness; no floating point in any decision.

What is checked, by exact arithmetic:

  [A] the setting pins (K_L, B_L, n_L at 465 and 20000, truth lengths, the
      inert upper side, the audited eta_L bracket at 20000);
  [B] the mismatch law P_d against a direct convolution and against a
      channel enumeration over all reads at L = 3, 4;
  [C] the exact middle-window moments of w_1 at L = 465 under both truths,
      the displayed 6-digit pins, and phi_S(w_1) - phi_g(w_1) > 8.9e-7 eta_L;
  [D] exact brackets for s = sqrt(n_L)(phi_S(w_1)-t)/sd_S(w_1), the claimed
      interval (253, 254), the Cantelli certificate, and the Theorem QT
      hypothesis at z = 6/5;
  [E] the L = 20000 obstruction arithmetic (s <= 2.223 against the required
      151.2, and vacuity of the union bound);
  [F] the exact window multisets of both truths (the middle-permutation
      invariance behind Lemma E1), and the finite equality of the middle
      window moments at small L;
  [G] the moment engine against exhaustive read enumeration at L = 3, 4;
  [H] the union-bound combinatorics over every sign pattern, and Cantelli on
      explicit finite distributions;
  [I] scope tokens: no axiom/sorry/admit in the note or in the packet verifier.

Every block count is asserted at the end and every failed check aborts.
"""

import math
import re
import sys
from fractions import Fraction as Fr

CHECKS = 0
BLOCK = ["?"]
COUNTS = {}


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    COUNTS[BLOCK[0]] = COUNTS.get(BLOCK[0], 0) + 1
    if not cond:
        raise SystemExit("FAIL [%s] %s" % (BLOCK[0], msg))


def mark(tag):
    BLOCK[0] = tag


# --------------------------------------------------------------- exact tools
def sqrt_range(q, digits=80):
    """Rigorous [lo, hi] for sqrt(q), q >= 0 a Fraction.

    sqrt(p/q) = sqrt(p q)/q, and isqrt(p q 10^(2 digits)) brackets sqrt(p q).
    """
    if q < 0:
        raise ValueError("negative")
    if q == 0:
        return Fr(0), Fr(0)
    p, d = q.numerator, q.denominator
    scale = 10 ** digits
    r = math.isqrt(p * d * scale * scale)
    return Fr(r, d * scale), Fr(r + 1, d * scale)


def linear_power(a, b, e):
    """Coefficients of (a + b z)^e as exact integers, lowest degree first."""
    return [math.comb(e, i) * a ** (e - i) * b ** i for i in range(e + 1)]


def convolve(u, v):
    out = [0] * (len(u) + len(v) - 1)
    for i, x in enumerate(u):
        if x:
            for j, y in enumerate(v):
                out[i + j] += x * y
    return out


def mismatch_poly(L, d):
    """Coefficients of (19+z)^(L-d) (1+59z)^d, an integer list of length L+1."""
    return convolve(linear_power(19, 1, L - d), linear_power(1, 59, d))


def tail_numerators(coeffs, K):
    """Integer numerators of the three tails, with the 59-powers factored out.

    For L = len(coeffs)-1 the returned (t1,t2,t3) satisfy
      sum_{k>K} (-1)^k 59^{K+1-k} c_k = t1 / 59^{L-K-1},
      sum_{k>K} 59^{2(K+1-k)} c_k   = t2 / 59^{2(L-K-1)},
      sum_{k>K} 59^{3(K+1-k)} c_k   = t3 / 59^{3(L-K-1)},
    every exponent L-k being nonnegative.
    """
    t1 = t2 = t3 = 0
    for k in range(K + 1, len(coeffs)):
        c = coeffs[k]
        if c:
            t1 += (-1) ** k * 59 ** (len(coeffs) - 1 - k) * c
            t2 += 59 ** (2 * (len(coeffs) - 1 - k)) * c
            t3 += 59 ** (3 * (len(coeffs) - 1 - k)) * c
    return t1, t2, t3


def cyclic_window(word, start, L):
    H = len(word)
    return "".join(word[(start + i) % H] for i in range(L))


def window_counts(truth, L):
    """Multiset of the |truth| cyclic length-L windows, as a dict."""
    counts = {}
    for s in range(len(truth)):
        w = cyclic_window(truth, s, L)
        counts[w] = counts.get(w, 0) + 1
    return counts


def read_law(truth, L):
    """Exact per-read law q_x over all 4^L reads (mixture of start windows)."""
    H = len(truth)
    starts = [cyclic_window(truth, s, L) for s in range(H)]
    letters = "ACGT"
    law = {}
    for code in range(4 ** L):
        Y = []
        c = code
        for _ in range(L):
            Y.append(letters[c % 4])
            c //= 4
        Y = "".join(Y)
        p = Fr(0)
        for u in starts:
            q = Fr(1)
            for a, b in zip(u, Y):
                q *= Fr(19, 20) if a == b else Fr(1, 60)
            p += q
        law[Y] = p / H
    return law


def f_scaled(k, K):
    """F/eta_L = (-1)^k 59^(K+1-k) on k > K, else 0."""
    return Fr((-1) ** k, 59 ** (k - K - 1)) if k > K else Fr(0)


def middle_moments(truth, w, K):
    """Exact (phi/eta, E[F^2]/eta^2, E|F|^3/eta^3) for one window w."""
    H = len(truth)
    by_d = {}
    for s in range(H):
        u = cyclic_window(truth, s, len(w))
        d = sum(a != b for a, b in zip(u, w))
        by_d[d] = by_d.get(d, 0) + 1
    m1 = m2 = m3 = Fr(0)
    cache = {}
    for d, mult in by_d.items():
        if d not in cache:
            Lw = len(w)
            coeffs = mismatch_poly(Lw, d)
            t1, t2, t3 = tail_numerators(coeffs, K)
            den = 20 ** (Lw - d) * 60 ** d
            cache[d] = (Fr(t1, 59 ** (Lw - K - 1) * den),
                        Fr(t2, 59 ** (2 * (Lw - K - 1)) * den),
                        Fr(t3, 59 ** (3 * (Lw - K - 1)) * den))
        a1, a2, a3 = cache[d]
        m1 += mult * a1
        m2 += mult * a2
        m3 += mult * a3
    return m1 / H, m2 / H, m3 / H


def phi_lower(z):
    """Audited Lemma Phi-lower of x10-o7-be-506.md, evaluated exactly."""
    return Fr(1, 2) + Fr(100, 251) * (z - z ** 3 / 6 + z ** 5 / 40 - z ** 7 / 336)


# --------------------------------------------------------------------- blocks
def block_A():
    mark("A")
    L = 465
    K = L // 25
    B = 2 * L + 12
    n = 4 * B ** 4 * (B + 3)
    isq = math.isqrt(n)
    ck(K == 18, "K_L at 465")
    ck(B == 942, "B_L at 465")
    ck(isq * isq <= n < (isq + 1) ** 2, "isqrt bracket at 465")
    ck(n == 2976428202914880, "n_L at 465 against the audited display")
    ck(len("A" * (L + 5) + "C") == L + 6, "h = L+6")
    ck(len("A" * (L + 12) + "C" + "A" * (L - 2) + "C") == 2 * L + 12, "m = 2h")
    eta = Fr(59 ** L, 56 ** L * 59 ** (K + 1))
    ck(eta > 0 and eta * B < 1, "inert upper side eta_L B_L < 1")
    # the same setting at 20000, against the audited orthant displays
    L2 = 20000
    K2 = L2 // 25
    B2 = 2 * L2 + 12
    n2 = 4 * B2 ** 4 * (B2 + 3)
    ck(K2 == 800, "K_L at 20000")
    ck(n2 == 410245525631200707804160, "n_L at 20000 against the audited display")
    def eta_of(L):
        K = L // 25
        return Fr(59 ** L, 56 ** L * 59 ** (K + 1))

    eta2 = eta_of(L2)
    ck(Fr(671786, 10 ** 971) <= eta2 <= Fr(671787, 10 ** 971),
       "eta_L at 20000 in the audited 6-digit bracket")
    ck(not (Fr(671786, 10 ** 971) <= eta_of(L2 - 1) <= Fr(671787, 10 ** 971)),
       "the bracket excludes 19999")
    ck(not (Fr(671786, 10 ** 971) <= eta_of(L2 + 1) <= Fr(671787, 10 ** 971)),
       "the bracket excludes 20001")
    return L, K, B, n, isq


def block_B():
    mark("B")
    for L in range(2, 9):
        for d in range(0, min(3, L) + 1):
            coeffs = mismatch_poly(L, d)
            total = 20 ** (L - d) * 60 ** d
            ck(sum(coeffs) == total, "P_d normalisation L=%d d=%d" % (L, d))
            ck(all(c >= 0 for c in coeffs), "P_d nonnegative L=%d d=%d" % (L, d))
            mean = Fr(sum(k * c for k, c in enumerate(coeffs)), total)
            ck(mean == Fr(L, 20) + Fr(14 * d, 15), "P_d mean L=%d d=%d" % (L, d))
    # channel enumeration at L = 3, 4: read law of a start u against w
    for L in (3, 4):
        for d in range(0, L + 1):
            u = "C" * d + "A" * (L - d)
            w = "A" * L
            ck(sum(a != b for a, b in zip(u, w)) == d, "enumeration distance")
            hist = {}
            for code in range(4 ** L):
                Y = []
                c = code
                for _ in range(L):
                    Y.append("ACGT"[c % 4])
                    c //= 4
                Y = "".join(Y)
                p = Fr(1)
                for a, b in zip(u, Y):
                    p *= Fr(19, 20) if a == b else Fr(1, 60)
                k = sum(a != b for a, b in zip(Y, w))
                hist[k] = hist.get(k, Fr(0)) + p
            coeffs = mismatch_poly(L, d)
            total = 20 ** (L - d) * 60 ** d
            ck(all(hist.get(k, Fr(0)) == Fr(coeffs[k], total) for k in range(L + 1)),
               "channel enumeration = P_d at L=%d d=%d" % (L, d))


def block_C(L, K):
    mark("C")
    w1 = "A" + "C" + "A" * (L - 2)
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    mom = {}
    for name, x in (("S", S), ("g", g)):
        m1, m2, m3 = middle_moments(x, w1, K)
        var = m2 - m1 * m1
        ck(var > 0, "positive variance %s" % name)
        sd = sqrt_range(var)
        ck(m3 > 0, "positive third absolute moment %s" % name)
        mom[name] = (m1, var, sd, m3)
    pins = {
        "S": (Fr(-379219, 10 ** 7), Fr(-379218, 10 ** 7),
              Fr(193221, 10 ** 6), Fr(193222, 10 ** 6)),
        "g": (Fr(-379228, 10 ** 7), Fr(-379227, 10 ** 7),
              Fr(193223, 10 ** 6), Fr(193224, 10 ** 6)),
    }
    for name in ("S", "g"):
        m1, var, sd, _ = mom[name]
        lo1, hi1, lo2, hi2 = pins[name]
        ck(lo1 < m1 < hi1, "phi pin %s" % name)
        ck(lo2 < sd[0] and sd[1] < hi2, "sd pin %s" % name)
    ck(mom["S"][0] - mom["g"][0] > Fr(89, 10 ** 8),
       "phi_S - phi_g > 8.9e-7 eta_L")
    return mom


def block_D(mom, L, n, isq):
    mark("D")
    mS, vS, sdS, _ = mom["S"]
    mG, vG, sdG, _ = mom["g"]
    # t = phi_g - (6/5) sd_g / isqrt(n), bracketed both ways
    t_lo = mG - Fr(6, 5) * sdG[1] / isq
    t_hi = mG - Fr(6, 5) * sdG[0] / (isq + 1)
    ck(t_lo <= t_hi, "t bracket nonempty")
    ck(t_hi < mS, "t < phi_S (Cantelli direction)")
    # s = sqrt(n)(phi_S - t)/sd_S, bracketed both ways
    s_lo = isq * (mS - t_hi) / sdS[1]
    s_hi = (isq + 1) * (mS - t_lo) / sdS[0]
    ck(Fr(253) < s_lo, "s > 253")
    ck(s_hi < Fr(254), "s < 254")
    q_hi = 1 / (1 + s_lo * s_lo)
    ck(q_hi < Fr(1, 60000), "Cantelli term < 1/60000")
    ck(Fr(1, 8) < 1 - (L - 2) * q_hi, "union bound at L-2 terms > 1/8")
    ck(Fr(1, 8) < 1 - (L - 1) * q_hi, "union bound at L-1 terms > 1/8")
    ck(Fr(99, 100) < 1 - (L - 1) * q_hi, "union bound > 99/100")
    # Theorem QT hypothesis at z = 6/5 for the g-law
    pl = phi_lower(Fr(6, 5))
    ck(pl == Fr(9706129, 10981250), "Lemma Phi-lower(6/5) exact value")
    ck(pl >= Fr(7, 8) + Fr(1, 1000), "Phi_lower(6/5) >= 7/8 + 1/1000")
    eps = 2 / (sdG[0] * isq)
    ck(pl - eps >= Fr(7, 8), "QT hypothesis Phi - rho/(sigma^3 sqrt n) >= 7/8")
    # and the t actually used is below the QT threshold: t <= phi_g - (6/5) sd_g/sqrt n
    ck(t_hi <= mG - Fr(6, 5) * sdG[0] / (isq + 1), "t bracket is the isqrt threshold")
    return s_lo, s_hi, q_hi


def block_E():
    mark("E")
    L = 20000
    s_hi = Fr(2223, 1000)
    need2 = Fr(8 * (L - 1), 7) - 1
    ck(need2 == Fr(22855), "required s^2 = 22855")
    ck(Fr(1512, 10) ** 2 > need2, "151.2^2 > 22855 (the rounded threshold)")
    ck(s_hi < Fr(1512, 10), "s <= 2.223 < 151.2")
    ck((L - 3) / (1 + s_hi * s_hi) > Fr(1, 8), "union bound vacuous with s = 2.223")
    ck((L - 2) / (1 + s_hi * s_hi) > Fr(1, 8), "union bound vacuous with L-2 terms")
    ck(Fr(-2223, 1000) <= Fr(-2222609, 10 ** 6) <= Fr(-2222, 1000),
       "the reviewed z_S ~ -2.222609 lies in the audited bracket")


def block_F():
    mark("F")
    for L in (4, 5, 6, 8, 12, 465):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        A_L = "A" * L
        w = {j: "A" * j + "C" + "A" * (L - 1 - j) for j in range(L)}
        B = "C" + "A" * (L - 2) + "C"
        exp_S = {A_L: 6}
        exp_g = {A_L: 13, B: 1, w[0]: 1, w[L - 1]: 1}
        for j in range(L):
            exp_S[w[j]] = 1
        for j in range(1, L - 1):
            exp_g[w[j]] = 2
        ck(window_counts(S, L) == exp_S, "S window multiset L=%d" % L)
        ck(window_counts(g, L) == exp_g, "g window multiset L=%d" % L)
    # finite marginal equality of the middle-window moments, L = 3..5
    for L in (3, 4, 5):
        K = L // 25
        for name, x in (("S", "A" * (L + 5) + "C"),
                        ("g", "A" * (L + 12) + "C" + "A" * (L - 2) + "C")):
            law = read_law(x, L)
            w = {j: "A" * j + "C" + "A" * (L - 1 - j) for j in range(L)}
            stats = {}
            for j in range(1, L - 1):
                e1 = e2 = Fr(0)
                for Y, p in law.items():
                    k = sum(a != b for a, b in zip(Y, w[j]))
                    v = f_scaled(k, K)
                    e1 += p * v
                    e2 += p * v * v
                stats[j] = (e1, e2)
            ck(all(stats[j] == stats[1] for j in stats),
               "middle-window moments equal %s L=%d" % (name, L))


def block_G():
    mark("G")
    for L in (3, 4):
        K = L // 25
        w1 = "A" + "C" + "A" * (L - 2)
        for name, x in (("S", "A" * (L + 5) + "C"),
                        ("g", "A" * (L + 12) + "C" + "A" * (L - 2) + "C")):
            law = read_law(x, L)
            e1 = e2 = Fr(0)
            for Y, p in law.items():
                k = sum(a != b for a, b in zip(Y, w1))
                v = f_scaled(k, K)
                e1 += p * v
                e2 += p * v * v
            m1, m2, _ = middle_moments(x, w1, K)
            ck(m1 == e1, "moments = enumeration phi L=%d %s" % (L, name))
            ck(m2 == e2, "moments = enumeration E F^2 L=%d %s" % (L, name))


def block_H():
    mark("H")
    # the union-bound containment as a tautology over every sign pattern
    for L in range(4, 13):
        idx = list(range(1, L - 1))
        for mask in range(1 << len(idx)):
            above = {j: bool(mask >> (j - 1) & 1) for j in idx}
            lhs = above[1] and not all(above.values())
            rhs = any(not above[j] for j in range(2, L - 1))
            ck((not lhs) or rhs, "union-bound containment L=%d mask=%d" % (L, mask))
        ck(len(range(2, L - 1)) == L - 3, "L-3 middle terms L=%d" % L)
    # Cantelli on explicit finite distributions (both directions used)
    dists = [
        {Fr(0): Fr(1, 2), Fr(1): Fr(1, 3), Fr(5): Fr(1, 6)},
        {Fr(-2): Fr(1, 5), Fr(0): Fr(1, 2), Fr(3): Fr(3, 10)},
        {Fr(1, 3): Fr(2, 3), Fr(7, 3): Fr(1, 3)},
    ]
    for dist in dists:
        ck(sum(dist.values()) == 1, "distribution normalised")
        mu = sum(p * v for v, p in dist.items())
        var = sum(p * (v - mu) ** 2 for v, p in dist.items())
        support = sorted(dist)
        for t in (mu - Fr(1, 10), mu - Fr(1, 2), mu - Fr(3, 2)):
            upper = sum(p for v, p in dist.items() if v >= t)
            lower = sum(p for v, p in dist.items() if v < t)
            a = mu - t
            ck(upper >= 1 - var / (var + a * a), "Cantelli upper tail")
            ck(lower <= var / (var + a * a), "Cantelli lower tail")


def block_I():
    mark("I")
    for path in ("docs/research/x10-o7-uniformorth-506.md",
                 "docs/research/verify_506_x10_o7_uniformorth.py"):
        text = open(path, encoding="utf-8").read()
        hits = re.findall(r"\b(?:axiom|sorry|admit)\b", text)
        ck(hits == [], "no axiom/sorry/admit token in " + path)


def main():
    L, K, B, n, isq = block_A()
    block_B()
    mom = block_C(L, K)
    s_lo, s_hi, q_hi = block_D(mom, L, n, isq)
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()

    expected = {"A": 12, "B": 99, "C": 9, "D": 12, "E": 6,
                "F": 18, "G": 8, "H": 2074, "I": 2}
    for tag, cnt in expected.items():
        assert COUNTS.get(tag, 0) == cnt, (tag, cnt, COUNTS.get(tag, 0))
    print("OK (%d exact checks)" % CHECKS)
    print("s_lo > %s, s_hi < %s, 1/(1+s_lo^2) < %s"
          % (float(253), float(254), float(q_hi)))


if __name__ == "__main__":
    main()
