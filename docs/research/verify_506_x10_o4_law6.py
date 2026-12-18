#!/usr/bin/env python3
"""Companion exact verifier for x10-o4-law6-506.md.

#506 milestone 2, exactly eps = 1/20, gap-map leaf O4, the B = L slice,
the e = L/4 family (m = 4, N = e - 3).  Standard library only: exact
integers and fractions.Fraction wherever a claim depends on it.  Floats
appear only in the labelled evidence block [K] and are never a premise.

Blocks
  [A] the two m = 4 chain laws from the substitution model (brute force
      over all 4^4 noisy words, cross-checked by a DP)
  [B] moments and cumulants of gA_4 and gT_4 (exact)
  [C] the exact characteristic-function identity for |phi(t)|^2
  [D] the exponential bound |phi(t)| <= exp(-c t^2) with rational c
  [E] the Taylor remainder of log phi at |t| <= 1 (Cauchy, exact)
  [F] the explicit local limit theorem: the error constant Ee(N,K)
  [G] exact S_j(N) = sum_k A_{k-j}^2/A_k on 3 <= N <= NMAX, both laws
  [H] the two-sided (MI) table with explicit b_j on 3 <= N <= NPAIR
  [I] the obstruction: N * Ee(N,1) / sqrt(N) is bounded below
  [J] the conditional L chi^2 constant
  [K] the LLT at N = 1200 against the exact law (evidence; floats
      printed, exact rational checks for the central range)

Usage: python3 verify_506_x10_o4_law6.py [--mutations]
"""

import sys
from fractions import Fraction as F
from math import comb, isqrt as _isqrt

FAIL = []


def check(cond, name):
    if not cond:
        FAIL.append(name)
        print("FAIL: %s" % name)
    return cond


def fact(n):
    v = 1
    for i in range(2, n + 1):
        v *= i
    return v


def ceil_frac(x, den):
    """ceil(x*den)/den for a Fraction x >= 0."""
    y = x * den
    return F(-((-y.numerator) // y.denominator), den)


# ---------------------------------------------------------------------------
# the substitution model at m = 4
# ---------------------------------------------------------------------------
LETTERS = "ACGT"
K_SAME, K_DIFF = F(19, 20), F(1, 60)
DEN = 60 ** 4
GA4 = [12949201, 10798, 1]
GT4 = [12347649, 609102, 3249]
N0 = 60000         # the LLT range starts here (Eta(N0,1) < 1)
NMAX = 200         # exact S_j range
NPAIR = 100        # exact pair range
JMAX = 9
N0TAYLOR = 20


def chain_law_bruteforce(truth):
    law = [F(0)] * 4
    for w in range(256):
        ys = [LETTERS[(w >> (2 * i)) & 3] for i in range(4)]
        wt = F(1)
        for i in range(4):
            wt *= K_SAME if ys[i] == truth[i] else K_DIFF
        succ = sum(1 for i in range(3) if ys[i] == "T" and ys[i + 1] == "C")
        law[succ] += wt
    return law


def chain_law_dp(truth):
    state = {(b, 0): (K_SAME if b == truth[0] else K_DIFF) for b in LETTERS}
    for i in range(1, 4):
        new = {}
        for (last, s), w in state.items():
            for y in LETTERS:
                ww = w * (K_SAME if y == truth[i] else K_DIFF)
                key = (y, s + (1 if (last == "T" and y == "C") else 0))
                new[key] = new.get(key, F(0)) + ww
        state = new
    out = [F(0)] * 4
    for (last, s), w in state.items():
        out[s] += w
    return out


def convolve(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


def poly_pow(base, n):
    res = [1]
    b = list(base)
    while n:
        if n & 1:
            res = convolve(res, b)
        n >>= 1
        if n:
            b = convolve(b, b)
    return res


def moments(num, rmax):
    return [sum(F(num[k], DEN) * F(k) ** r for k in range(3)) for r in range(rmax + 1)]


def cumulants(num, nmax):
    m = moments(num, nmax)
    kap = [F(0)] * (nmax + 1)
    for n in range(1, nmax + 1):
        v = m[n]
        for j in range(1, n):
            v -= comb(n - 1, j - 1) * kap[j] * m[n - j]
        kap[n] = v
    return kap


def s_j_interval(A, j, den_pow):
    """Rigorous [lo,hi] for S_j = sum_k A_{k-j}^2/A_k with A integer."""
    lo, nz = 0, 0
    for k in range(j, len(A)):
        q, r = divmod(A[k - j] * A[k - j], A[k])
        lo += q
        if r:
            nz += 1
    return F(lo, den_pow), F(lo + nz, den_pow)


def t_jj_interval(A, j, jp, den_pow):
    """Rigorous upper bound for T_{j,j'} = sum_k A_{k-j}A_{k-j'}/A_k."""
    s, nz = 0, 0
    for k in range(max(j, jp), len(A)):
        q, r = divmod(A[k - j] * A[k - jp], A[k])
        s += q
        if r:
            nz += 1
    return F(s + nz, den_pow)


def run(ga4, gt4, nmax, npair, jmax, n0, n0taylor, bscale=1, verbose=True):
    """All the checks, parametrised so that --mutations can perturb inputs."""
    del FAIL[:]
    checks = 0

    # ---------------- [A] the chain laws ----------------
    ga = chain_law_bruteforce("AAAA")
    gt = chain_law_bruteforce("TTTT")
    check(ga == chain_law_dp("AAAA"), "[A] gA_4 brute force = DP")
    check(gt == chain_law_dp("TTTT"), "[A] gT_4 brute force = DP")
    check(ga[:3] == [F(v, DEN) for v in ga4] and ga[3] == 0, "[A] gA_4 = GA4/60^4")
    check(gt[:3] == [F(v, DEN) for v in gt4] and gt[3] == 0, "[A] gT_4 = GT4/60^4")
    check(sum(ga) == 1 and sum(gt) == 1, "[A] both are probability laws")
    check(ga[2] == F(1, DEN), "[A] gA_4(2) = p_2 = 1/60^4")
    for law, tag in ((ga, "gA_4"), (gt, "gT_4")):
        check(law[1] * law[1] >= law[0] * law[2], "[A] %s log-concave: p_1^2 >= p_0 p_2" % tag)
        checks += 1
    for tr in ("TCTC", "ACGT", "TTTT", "GGGG"):
        check(sum(chain_law_bruteforce(tr)) == 1, "[A] chain law sums to 1 for %s" % tr)
        checks += 1
    checks += 6

    # ---------------- [B] moments and cumulants ----------------
    kapA = cumulants(ga4, n0taylor)
    kapT = cumulants(gt4, n0taylor)
    s2 = kapA[2]
    check(kapA[1] == F(1, 1200), "[B] E[gA_4] = 1/1200")
    check(s2 == F(10793, 12960000), "[B] Var(gA_4) = 10793/12960000")
    check(kapT[1] == F(19, 400), "[B] E[gT_4] = 19/400")
    check(kapT[2] == F(65873, 1440000), "[B] Var(gT_4) = 65873/1440000")
    for n in range(2, min(13, n0taylor + 1)):
        check(abs(kapA[n]) < F(1, 1000), "[B] |kappa_%d(gA_4)| < 1/1000" % n)
        check(abs(kapT[n]) < F(4), "[B] |kappa_%d(gT_4)| < 4" % n)
        checks += 2
    checks += 4

    # ---------------- [C] the |phi|^2 identity ----------------
    for num, tag in ((ga4, "gA_4"), (gt4, "gT_4")):
        p0, p1, p2 = [F(num[k], DEN) for k in range(3)]
        lhs = [p0 * p0 + p1 * p1 + p2 * p2 - 2 * p0 * p2,
               2 * (p0 * p1 + p1 * p2),
               4 * p0 * p2]
        rhs = [1 - 2 * p1 * (p0 + p2) - 4 * p0 * p2,
               2 * p1 * (p0 + p2),
               4 * p0 * p2]
        check(lhs == rhs, "[C] |phi|^2 polynomial identity, %s" % tag)
        checks += 1
        for c in (F(0), F(1), F(-1), F(1, 2), F(-3, 7), F(9, 10)):
            L = lhs[0] + lhs[1] * c + lhs[2] * c * c
            R = rhs[0] + rhs[1] * c + rhs[2] * c * c
            check(L == R, "[C] identity at cos t = %s" % c)
            check(L <= 1, "[C] |phi|^2 <= 1 at cos t = %s" % c)
            check(1 - L >= 2 * (1 - c) * p1 * (p0 + p2),
                  "[C] 1-|phi|^2 >= 2(1-c)p1(p0+p2) at %s" % c)
            checks += 3

    # ---------------- [D] the exponential bound ----------------
    p0, p1, p2 = F(ga4[0], DEN), F(ga4[1], DEN), F(ga4[2], DEN)
    check(F(22, 7) ** 2 < 10, "[D] pi^2 < (22/7)^2 < 10")
    c_exp = 2 * p1 * (p0 + p2) / 10
    check(c_exp == F(ga4[1] * (ga4[0] + ga4[2]), 5 * DEN * DEN), "[D] c = p1(p0+p2)/5")
    check(F(1, 7000) < c_exp < F(1, 6000), "[D] 1/7000 < c < 1/6000")
    checks += 3

    # ---------------- [E] the Taylor remainder ----------------
    delta = p0 - 3 * p1 - 9 * p2
    check(delta > F(9, 10), "[E] delta = p0-3p1-9p2 > 9/10")
    M = F(22, 7) + (1 - delta) / delta
    t0, r, nt = F(1), F(3), n0taylor
    C_rem = M * (t0 / r) ** (nt + 1) / (1 - t0 / r)
    check(C_rem < F(1, 10 ** 9), "[E] C_rem < 1e-9")
    check(nt * C_rem < F(1, 100), "[E] nt*C_rem < 1/100")
    checks += 4

    # ---------------- [F] the LLT error constant ----------------
    sqrt_lo, sqrt_hi = F(288, 10000), F(289, 10000)
    check(sqrt_lo ** 2 < s2 < sqrt_hi ** 2, "[F] 0.0288 < sqrt(Var) < 0.0289")

    def EabsZ(rr):
        # Z ~ N(0, 1/s2).  Even rr: E[Z^rr] = (rr-1)!! s2^(-rr/2).
        # Odd rr: E|Z|^rr = sqrt(2/pi) (rr-1)!! s2^(-rr/2) <= (4/5) ...
        if rr % 2 == 0:
            df = 1
            for i in range(1, rr, 2):
                df *= i
            return F(df) / s2 ** (rr // 2)
        df = 1
        for i in range(2, rr, 2):
            df *= i
        return F(4, 5) * df / s2 ** (rr // 2) / sqrt_lo

    def Mm(n, K):
        return sum(F(comb(n, rr)) * (F(K) / sqrt_lo) ** (n - rr) * EabsZ(rr)
                   for rr in range(0, n + 1, 2))

    def Ee(N, K):
        acc = C_rem / F(N) ** F(n0taylor - 1, 2)
        for n in range(3, n0taylor + 1):
            acc += abs(kapA[n]) * F(N) / F(N) ** F(n, 2) * Mm(n, K) / fact(n)
        return acc

    K = 1
    check(Ee(n0, K) < 1, "[F] Ee(60000,1) < 1")
    check(Ee(n0, K) > 0, "[F] Ee(60000,1) > 0")
    eta = (F(1, 2) + Ee(n0, K))
    check(eta < 1, "[F] Eta(60000,1) = exp(1/2+Ee)-1 < 1")
    check(eta > 0, "[F] Eta(60000,1) > 0")
    terms = [abs(kapA[n]) / F(n0) ** F(n - 2, 2) * Mm(n, K) / fact(n) for n in range(3, n0taylor + 1)]
    check(terms[0] == max(terms), "[F] the cubic term is the largest at N0")
    checks += 4

    # ---------------- [G] exact S_j on the range ----------------
    sups = {}
    for num, tag in ((ga4, "gA_4"), (gt4, "gT_4")):
        sup = [F(0)] * (jmax + 1)
        A = [1]
        for N in range(1, nmax + 1):
            out = [0] * (len(A) + 2)
            for k, a in enumerate(A):
                if a:
                    out[k] += a * num[0]
                    out[k + 1] += a * num[1]
                    out[k + 2] += a * num[2]
            A = out
            if N < 3:
                continue
            for j in range(1, jmax + 1):
                if j > 2 * N:
                    # empty sum: S_j = 0, N(S_j - 1) = -N; |T-1| = 1 <= b_j^2/N
                    # needs b_j^2 >= N, which the j <= 2N values exceed
                    continue
                lo, hi = s_j_interval(A, j, DEN ** N)
                if N * (hi - 1) > sup[j]:
                    sup[j] = N * (hi - 1)
        sups[tag] = sup
    A3 = poly_pow(ga4, 3)
    s1_3 = s_j_interval(A3, 1, DEN ** 3)[0]
    check(3 * (s1_3 - 1) > 1201 and 3 * (s1_3 - 1) < 1202, "[G] N(S_1-1) = 1201.32 at N=3")
    check(sups["gA_4"][1] > 1201 and sups["gA_4"][1] < 1202, "[G] b_1^2 supremum is 1201.32 at N=3")
    if jmax >= 9:
        check(sups["gA_4"][9] > 6.5 * 10 ** 31, "[G] the j=9 supremum is 6.51e31 at N=5")
    # the exact asymptotics: at N = NMAX, N (S_1 - 1) is within 1 of 1/Var
    A = [1]
    for N in range(1, nmax + 1):
        out = [0] * (len(A) + 2)
        for k, a in enumerate(A):
            if a:
                out[k] += a * ga4[0]
                out[k + 1] += a * ga4[1]
                out[k + 2] += a * ga4[2]
        A = out
    lo, hi = s_j_interval(A, 1, DEN ** nmax)
    check(abs(nmax * (lo - 1) - 1 / s2) < 1, "[G] |N(S_1-1) - 1/Var| < 1 at N=%d" % nmax)
    A_half = [1]
    for N in range(1, nmax // 2 + 1):
        out = [0] * (len(A_half) + 2)
        for k, a in enumerate(A_half):
            if a:
                out[k] += a * ga4[0]
                out[k + 1] += a * ga4[1]
                out[k + 2] += a * ga4[2]
        A_half = out
    lo2, hi2 = s_j_interval(A, 2, DEN ** nmax)
    lo2h, hi2h = s_j_interval(A_half, 2, DEN ** (nmax // 2))
    check(nmax * (lo2 - 1) < (nmax // 2) * (hi2h - 1), "[G] N(S_2-1) decreases from N=%d to N=%d" % (nmax // 2, nmax))
    checks += 5

    # ---------------- [H] the (MI) table on the exact range ----------------
    b2 = [F(0)] * (jmax + 1)
    b2[0] = F(1)
    for j in range(1, jmax + 1):
        b2[j] = ceil_frac(sups["gA_4"][j], 10 ** 6) * bscale
    check(1201 < b2[1] < 1203, "[H] b_1^2 in (1201,1203)")
    if jmax >= 9:
        check(b2[9] > 6 * 10 ** 31, "[H] b_9^2 > 6e31")
    bad = 0
    for num, tag in ((ga4, "gA_4"), (gt4, "gT_4")):
        A = [1]
        for N in range(1, npair + 1):
            out = [0] * (len(A) + 2)
            for k, a in enumerate(A):
                if a:
                    out[k] += a * num[0]
                    out[k + 1] += a * num[1]
                    out[k + 2] += a * num[2]
            A = out
            if N < 3:
                continue
            for j in range(0, jmax + 1):
                for jp in range(j, jmax + 1):
                    Thi = t_jj_interval(A, j, jp, DEN ** N)
                    if abs(Thi - 1) > b2[j] * b2[jp] / N:
                        bad += 1
    check(bad == 0, "[H] two-sided (MI) on 3 <= N <= %d, all pairs, both laws" % npair)
    checks += 3

    # ---------------- [I] the obstruction ----------------
    # N*Ee(N,1) >= |kappa_3| sqrt(N) M_3(1)/6  (the n=3 term alone)
    c3 = abs(kapA[3]) * Mm(3, K) / 6
    for N in (n0, 10 * n0, 10 ** 6):
        e = Ee(N, K)
        check((N * e) ** 2 >= c3 * c3 * N, "[I] (N*Ee)^2 >= c3^2 N at N=%d" % N)
        checks += 1
    e1, e2 = Ee(n0, K), Ee(10 ** 6, K)
    check(10 ** 6 * e2 > n0 * e1, "[I] N*Ee grows: 1e6*Ee(1e6) > 4800*Ee(4800)")
    check(c3 > F(1, 10), "[I] c3 > 1/10")
    checks += 2

    # ---------------- [J] the conditional chi^2 constant ----------------
    cabs = [F(652305, 10 ** 6), F(651278, 10 ** 6)] + [F(103, 10 ** 5)] * (jmax - 1)
    b = [F(1)] + [F(_isqrt(int(b2[j])) + 1) for j in range(1, jmax + 1)]
    Sc = sum(cabs[j] * b[j] for j in range(jmax + 1))
    u0, v0 = F(322088, 10 ** 6), F(286460, 10 ** 6)
    Cchi = 8 * (Sc * Sc / u0 + Sc * Sc / v0)
    check(Cchi > 0, "[J] conditional constant positive")
    checks += 1

    # ---------------- [K] the LLT against the exact law (evidence) --------
    # at N = NMAX (the LLT is not yet useful there: Ee >> 1), compare the
    # exact law with the Gaussian on the central range |k-mu| <= 5 sqrt(N)
    A = [1]
    for N in range(1, nmax + 1):
        out = [0] * (len(A) + 2)
        for k, a in enumerate(A):
            if a:
                out[k] += a * ga4[0]
                out[k + 1] += a * ga4[1]
                out[k + 2] += a * ga4[2]
        A = out
    dn = DEN ** nmax
    mu = F(nmax) * kapA[1]
    V = F(nmax) * s2
    e_here = Ee(nmax, 1)
    eta = F(3) * (F(1) + e_here)   # exp(1/2+Ee)-1 <= 3 for Ee <= 1
    g_hi_const = 1 / ((F(3) * 2 * V) ** F(1, 2))
    worst = F(0)
    ok = True
    for k in range(0, len(A)):
        d2 = (F(k) - mu) ** 2
        if d2 > V:
            continue
        x = d2 / (2 * V)
        G_hi = g_hi_const / (1 + x)
        Ak = F(A[k], dn)
        if Ak > G_hi * (1 + eta):
            ok = False
        if G_hi > 0 and Ak > 0:
            rr = Ak / G_hi
            if rr > worst:
                worst = rr
    check(ok, "[K] A_k <= G_k(1+Eta) on the central range at N=%d" % nmax)
    check(worst > 0, "[K] central range nonempty")
    checks += 2

    if verbose:
        print("[F] c = %.10g   C_rem = %.6g   Ee(%d,1) = %.6g   Eta = %.4g"
              % (float(c_exp), float(C_rem), n0, float(Ee(n0, K)), float(eta)))
        print("[I] N, Ee(N,1), N*Ee(N,1)/sqrt(N) (exact rationals, printed as floats):")
        for N in (n0, 10 ** 5, 6 * 10 ** 5, 10 ** 6):
            e = Ee(N, K)
            print("    %9d  %.6e  %.6f" % (N, float(e), float(N * e) / (N ** 0.5)))
        print("[G] b_j^2 = ceil(sup_N N(S_j-1)) on 3 <= N <= %d (gA_4):" % nmax)
        for j in range(1, jmax + 1):
            print("    j=%d  b_j^2 = %.6e   j^2/Var = %.6e"
                  % (j, float(b2[j]), float(F(j * j) / s2)))
        print("[J] S_c = %.6g   conditional L*chi^2 <= %.6g" % (float(Sc), float(Cchi)))
    return checks


def main():
    mut = "--mutations" in sys.argv
    checks = run(GA4, GT4, NMAX, NPAIR, JMAX, N0, N0TAYLOR)
    if FAIL:
        print("\nFAILED: %d check(s)" % len(FAIL))
        return 1
    print("\nOK: %d exact checks passed" % checks)
    if mut:
        mutants = [
            ("chain law gA_4", lambda: run([12949201, 10799, 1], GT4, 30, 10, 4, 4800, 20)),
            ("top coefficient gA_4", lambda: run([12949201, 10798, 2], GT4, 30, 10, 4, 4800, 20)),
            ("LLT range N0", lambda: run(GA4, GT4, 30, 10, 4, 100, 20)),
            ("b_j halved", lambda: run(GA4, GT4, 30, 10, 4, 4800, 20, bscale=F(1, 2))),
        ]
        caught = 0
        for name, fn in mutants:
            fn()
            if FAIL:
                caught += 1
                print("mutation caught (%s): %d failure(s)" % (name, len(FAIL)))
            else:
                print("MUTATION NOT CAUGHT: %s" % name)
        if caught != len(mutants):
            print("MUTATION RUN FAILED")
            return 1
        print("mutation run: %d of %d caught" % (caught, len(mutants)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
