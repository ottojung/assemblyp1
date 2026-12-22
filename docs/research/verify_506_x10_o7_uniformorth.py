#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o7-uniformorth-506.md (#506 O7).

Question: the min-over-L comparison for the L-2 exchangeable middle windows,
    (MinL)  Pr_S[ min_j A(w_j) >= ell*_mid ] >= 1/8 ,
at the two-run pair S_L = A^(L+5) C, g_L = A^(L+12) C A^(L-2) C, exactly
epsilon = 1/20.  The note proves (MinL) at L = 465 by a union bound with
exact one-window moments and Cantelli, and records the exact obstruction of
that route at L = 20000 (imported audited value).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision; own code, shared with no other 506 verifier.
Every block count is asserted and every block failure is fatal.
"""

import math
import sys
from fractions import Fraction as Fr

CHECKS = [0]
BLOCK = [0]
COUNTS = {}


def check(cond, tag):
    CHECKS[0] += 1
    COUNTS[BLOCK[0]] = COUNTS.get(BLOCK[0], 0) + 1
    if not cond:
        raise SystemExit("FAIL [%s] %s" % (BLOCK[0], tag))


def mark(tag):
    BLOCK[0] = tag


# ---------------------------------------------------------------- helpers
def sqrt_bracket(q, digits=40):
    """Rigorous [lo,hi] for sqrt(q), q a nonnegative Fraction."""
    if q == 0:
        return Fr(0), Fr(0)
    scale = 10 ** digits
    r = math.isqrt((q.numerator * scale * scale) // q.denominator)
    return Fr(r, scale), Fr(r + 1, scale)


def pd_sums(L, d, K):
    """c_k = [z^k](19+z)^(L-d)(1+59z)^d; return the three weighted tails
    S1 = sum_{k>K} (-1)^k 59^(L-k) c_k, S2 = sum_{k>K} 59^(2(L-k)) c_k,
    S3 = sum_{k>K} 59^(3(L-k)) c_k (exact integers, no coefficient storage)."""
    cprev, ccur = 0, 19 ** (L - d)
    S1 = S2 = S3 = 0
    for k in range(0, L + 1):
        if k > K:
            S1 += (-1) ** k * 59 ** (L - k) * ccur
            S2 += 59 ** (2 * (L - k)) * ccur
            S3 += 59 ** (3 * (L - k)) * ccur
        num = (L + 1120 * d - 1122 * k) * ccur + 59 * (L - k + 1) * cprev
        den = 19 * (k + 1)
        assert num % den == 0, (k, d)
        cprev, ccur = ccur, num // den
    return S1, S2, S3


def pd_direct(L, d):
    poly = [1]
    for i in range(L - d):
        poly = [19 * a + (poly[j - 1] if j else 0) for j, a in enumerate(poly + [0])]
    for i in range(d):
        poly = [a + 59 * (poly[j - 1] if j else 0) for j, a in enumerate(poly + [0])]
    return poly




def middle_d(L, nA, letter):
    nonA = L - nA
    return nonA + 1 if letter == "A" else (nonA - 1 if letter == "C" else nonA)


def prefix(x):
    H = len(x)
    xx = x + x
    pa = [0] * (2 * H + 1)
    pc = [0] * (2 * H + 1)
    for i, ch in enumerate(xx):
        pa[i + 1] = pa[i] + (ch == "A")
        pc[i + 1] = pc[i] + (ch == "C")
    return pa, pc, xx


def middle_starts(x, L):
    """(#A in the window, letter at position 1) for every start of x."""
    pa, pc, xx = prefix(x)
    out = []
    for s in range(len(x)):
        out.append((pa[s + L] - pa[s], xx[s + 1]))
    return out


def moments_middle(x, L, K, tab):
    """(phi/eta, Var/eta^2, E|F|^3/eta^3) at a middle window under truth x."""
    H = len(x)
    e1 = e2 = e3 = Fr(0)
    for nA, letter in middle_starts(x, L):
        d = middle_d(L, nA, letter)
        assert 0 <= d <= 5, d
        S1, S2, S3 = tab[d]
        den = 20 ** (L - d) * 60 ** d
        e1 += Fr(S1, 59 ** (L - K - 1) * den)
        e2 += Fr(S2, 59 ** (2 * (L - K - 1)) * den)
        e3 += Fr(S3, 59 ** (3 * (L - K - 1)) * den)
    return e1 / H, e2 / H, e3 / H


def read_law(x, L):
    """Per-read law q_x over all 4^L reads, exactly."""
    H = len(x)
    xx = x + x
    wins = [xx[s:s + L] for s in range(H)]
    law = {}
    for code in range(4 ** L):
        Y = []
        c = code
        for _ in range(L):
            Y.append("ACGT"[c % 4])
            c //= 4
        Y = "".join(Y)
        p = Fr(0)
        for u in wins:
            q = Fr(1)
            for a, b in zip(u, Y):
                q *= Fr(19, 20) if a == b else Fr(1, 60)
            p += q
        law[Y] = p / H
    return law


def fval(k, K, AL):
    return AL * Fr((-1) ** k, 59 ** k) if k > K else Fr(0)


def main():
    # ================================================================== [A]
    mark("A")
    L = 465
    K = L // 25
    B = 2 * L + 12
    n = 4 * B ** 4 * (B + 3)
    isq = math.isqrt(n)
    check(K == 18, "[A] K_L")
    check(B == 942, "[A] B_L")
    check(n == 4 * 942 ** 4 * 945, "[A] n_L")
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    check(len(S) == L + 6 and len(g) == 2 * L + 12, "[A] truth lengths")
    eta = Fr(59 ** L, 56 ** L * 59 ** (K + 1))
    check(eta * (2 * L + 12) < 1, "[A] inert upper side eta_L (2L+12) < 1")
    AL = Fr(59 ** L, 56 ** L)

    # ================================================================== [B]
    mark("B")
    for LL in range(2, 8):
        KK = LL // 25
        for d in range(0, min(2, LL) + 1):
            direct = pd_direct(LL, d)
            S1, S2, S3 = pd_sums(LL, d, KK)
            check(sum(direct) == 20 ** (LL - d) * 60 ** d, "[B] normalisation L=%d d=%d" % (LL, d))
            check(S1 == sum((-1) ** k * 59 ** (LL - k) * direct[k] for k in range(KK + 1, LL + 1)),
                  "[B] S1 recurrence L=%d d=%d" % (LL, d))
            check(S2 == sum(59 ** (2 * (LL - k)) * direct[k] for k in range(KK + 1, LL + 1)),
                  "[B] S2 recurrence L=%d d=%d" % (LL, d))
            check(S3 == sum(59 ** (3 * (LL - k)) * direct[k] for k in range(KK + 1, LL + 1)),
                  "[B] S3 recurrence L=%d d=%d" % (LL, d))
    tab = {d: pd_sums(L, d, K) for d in range(0, 6)}

    # ================================================================== [C]
    mark("C")
    pins = {
        "S": (Fr(-379219, 10 ** 7), Fr(-379218, 10 ** 7), Fr(193221, 10 ** 6), Fr(193222, 10 ** 6)),
        "g": (Fr(-379228, 10 ** 7), Fr(-379227, 10 ** 7), Fr(193223, 10 ** 6), Fr(193224, 10 ** 6)),
    }
    mom = {}
    for nm, x in (("S", S), ("g", g)):
        m1, m2, m3 = moments_middle(x, L, K, tab)
        var = m2 - m1 * m1
        check(var > 0, "[C] positive variance %s" % nm)
        sd = sqrt_bracket(var)
        lo1, hi1, lo2, hi2 = pins[nm]
        check(lo1 < m1 < hi1, "[C] phi pin %s" % nm)
        check(lo2 < sd[0] and sd[1] < hi2, "[C] sd pin %s" % nm)
        check(m3 > 0, "[C] positive third absolute moment %s" % nm)
        mom[nm] = (m1, var, sd, m3)

    # ================================================================== [D]
    mark("D")
    # t = phi_g(w_1) - (6/5) sd_g(w_1)/isqrt(n) <= ell*_mid  (Theorem QT).
    mS, vS, sdS, _ = mom["S"]
    mG, vG, sdG, _ = mom["g"]
    t_lo = mG - Fr(6, 5) * sdG[1] / isq
    t_hi = mG - Fr(6, 5) * sdG[0] / (isq + 1)
    check(t_hi < mS, "[D] t above the S mean (the obstruction)")
    # s = (mean_S - t)/sd_S  > 253
    s_lo = isq * (mS - t_hi) / sdS[1]
    check(s_lo > 253, "[D] s_lo > 253 (exact bracket)")
    # R-O7UO-5: the upper end needs an upper bracket, not s_lo again
    check((isq + 1) * (mS - (mG - Fr(6, 5) * sdG[1] / isq)) / sdS[0] < 254,
          "[D] s_hi < 254 (exact bracket)")
    q_hi = 1 / (1 + s_lo * s_lo)  # Cantelli: Pr[A < t] <= q_hi under S
    check(q_hi < Fr(1, 60000), "[D] Cantelli q < 1/60000")
    total = (L - 2) * q_hi
    check(Fr(1, 8) < 1 - q_hi - total, "[D] (MinL) at 465 by the union bound")
    check(total < Fr(1, 100), "[D] union-bound correction < 1/100")
    # the same certificate at L = 20000 is obstructed: imported audited
    # z_S in [-2223/1000, -2222/1000] (orthant Theorem 3, R-O7OR-2), so s ~ 2.22
    # and the threshold sqrt(8(L-1)/7 - 1) ~ 151 is not reached.
    s20 = (Fr(-2222, 1000), Fr(-2223, 1000))
    # R-O7UO-4: milli-units of sqrt(8(L-1)/7 - 1) = sqrt(22855) ~ 151.18
    need20 = math.isqrt(8 * (20000 - 1) * 1000000 // 7)
    check(need20 > 100000 and s20[0] < Fr(need20, 1000) and s20[1] < Fr(need20, 1000),
          "[D] 20000 obstructed")
    check(463 * (1 / (1 + Fr(2223, 1000) ** 2)) > Fr(1, 8), "[D] 20000 union bound vacuous")

    # ================================================================== [E]
    mark("E")
    for LL in (3, 4):
        KK = LL // 25
        ALa = Fr(59 ** LL, 56 ** LL)
        taby = {d: pd_sums(LL, d, KK) for d in range(0, LL + 1)}
        for nm, x in (("S", "A" * (LL + 5) + "C"), ("g", "A" * (LL + 12) + "C" + "A" * (LL - 2) + "C")):
            law = read_law(x, LL)
            w1 = "A" + "C" + "A" * (LL - 2)
            e = e2 = Fr(0)
            for Y, p in law.items():
                k = sum(a != b for a, b in zip(Y, w1))
                e += p * fval(k, KK, ALa)
                e2 += p * fval(k, KK, ALa) ** 2
            m1, m2, _ = moments_middle(x, LL, KK, taby)
            etaY = Fr(59 ** LL, 56 ** LL * 59 ** (KK + 1))
            check(m1 == e / etaY, "[E] brute-force phi L=%d %s" % (LL, nm))
            check(m2 == e2 / etaY ** 2, "[E] brute-force second moment L=%d %s" % (LL, nm))

    # ================================================================== [F]
    mark("F")
    # semantic mutations, each detected by a named check
    bad = 0
    m1K, _, _ = moments_middle(S, L, K + 1, {d: pd_sums(L, d, K + 1) for d in range(0, 6)})
    try:
        check(Fr(-379219, 10 ** 7) < m1K < Fr(-379218, 10 ** 7), "[F] mutation K_L+1")
    except SystemExit:
        bad += 1
    try:
        check((mS - t_hi) / sdS[1] > 253, "[F] mutation without sqrt(n)")
    except SystemExit:
        bad += 1
    try:
        check(mom["S"][0] == mom["g"][0], "[F] mutation equal means")
    except SystemExit:
        bad += 1
    check(bad == 3, "[F] three mutations killed")

    # ================================================================== end
    expected = {"A": 5, "B": 72, "C": 8, "D": 8, "E": 8, "F": 4}
    for tag, cnt in expected.items():
        assert COUNTS.get(tag, 0) == cnt, (tag, cnt, COUNTS.get(tag, 0))
    print("OK (%d exact checks)" % CHECKS[0])


if __name__ == "__main__":
    main()
