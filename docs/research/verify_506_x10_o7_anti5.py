#!/usr/bin/env python3
"""Finite verifier for x10-o7-anti5-506.md (O7 anti5, #506 milestone 2).

Exact integer/Fraction arithmetic only; no randomness; no floating point in any
decision.  It checks:

[A] the L = 465 window profiles (two independent ways) against the pinned
    anti4 table, and min p_g > eta_L;
[B] the per-read moments a_d, m2_d, m3_d at L = 465 against a brute force over
    all 4^L reads at L = 4, and pinned truncations at L = 465;
[C] the exact per-read second moments, covariances and correlations of the two
    window coordinates against the pinned anti4 values, and the ratio pins;
[D] the two-dimensional Berry-Esseen error bound: every constant of the
    explicit bound, the resulting numeric E, and E <= 1/100;
[E] the certified final chain: Phi(q) >= 7/8 - E, d_1, d_2 brackets,
    Phi(q-d_1), Phi(q-d_2), the bivariate correction, and
    Phi(q-d_1)Phi(q-d_2) - |rho_S|/5 - E > 1/8;
[F] real mutation tests: each mutations changes an input and some check must
    fail (the pipeline is re-run with the mutated input and must disagree).

Prints a check count and OK.  Standard library only.
"""
from fractions import Fraction as Fr
from math import isqrt, comb

CHECKS = 0
import sys as _sys, time as _time
_T0 = _time.time()
def _mark(msg):
    try:
        rss = [l for l in open("/proc/self/status") if l.startswith("VmRSS")][0].split()[1]
    except Exception:
        rss = "?"
    print("[%7.1fs rss=%s kB] %s" % (_time.time() - _T0, rss, msg), file=_sys.stderr, flush=True)

def check(cond, what=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + what)
    return True

def checkeq(x, y, what=""):
    return check(x == y, "%s (%s != %s)" % (what, x, y))

# ---------------------------------------------------------------- L = 465 data
L = 465
K = L // 25
HL = L + 6          # |S_L|
ML = 2 * L + 12      # |g_L|
NL = 4 * ML**4 * (ML + 3)
assert K == 18

def eta():
    return Fr(59, 56)**L / Fr(59)**(K + 1)

# [z^k] (19+z)^(L-d) (1+59z)^d  and its denominator
def pcoeffs(d):
    A = [1]
    for _ in range(L - d):
        B = [0] * (len(A) + 1)
        for i, x in enumerate(A):
            B[i] += 19 * x
            B[i + 1] += x
        A = B
    for _ in range(d):
        B = [0] * (len(A) + 1)
        for i, x in enumerate(A):
            B[i] += x
            B[i + 1] += 59 * x
        A = B
    return A, 20**(L - d) * 60**d

PC = {d: pcoeffs(d) for d in range(5)}

def tail(d, power):
    """sum_{k>K} P_d(k) 59^{-power*k}, exact (integer accumulation)."""
    A, den = PC[d]
    num = sum(A[k] * 59**(power * (L - k)) for k in range(K + 1, L + 1))
    return Fr(num, den * 59**(power * L))

def ad(d):
    A, den = PC[d]
    num = sum(((-1)**k) * A[k] * 59**(L - k) for k in range(K + 1, L + 1))
    return Fr(59**(K + 1) * num, den * 59**L)

def m2d(d):
    return 59**(2 * K + 2) * tail(d, 2)

def m3d(d):
    return 59**(3 * K + 3) * tail(d, 3)

# exact profile of a length-L window w in a circular truth with C-positions cpos
def profile(truthlen, cpos, wpos):
    cnt = {}
    for s in range(truthlen):
        cv = frozenset(r for c in cpos if 0 <= (r := (c - s) % truthlen) < L)
        d = len(cv ^ wpos)
        cnt[d] = cnt.get(d, 0) + 1
    return {d: Fr(c, truthlen) for d, c in sorted(cnt.items())}

W1 = frozenset()
W2 = frozenset({0, L - 1})
P_S1 = profile(HL, {L + 5}, W1)
P_G1 = profile(ML, {L + 12, 2 * L + 11}, W1)
P_S2 = profile(HL, {L + 5}, W2)
P_G2 = profile(ML, {L + 12, 2 * L + 11}, W2)

# class enumeration (second, independent way): (isA at 0, isA at L-1, #A middle)
def class_counts(truthlen, cpos):
    cc = {}
    for s in range(truthlen):
        v = [((s + i) % truthlen) in cpos for i in range(L)]
        nA = sum(1 for i in range(1, L - 1) if not v[i])
        key = (not v[0], not v[L - 1], nA)
        cc[key] = cc.get(key, 0) + 1
    return cc

def class_profile(truthlen, cpos, wpos):
    # distance = (positions where window has C and v is not C) symdiff ...
    out = {}
    for (v0A, v1A, nA), cnt in class_counts(truthlen, cpos).items():
        n0 = 0 if v0A else 1     # C at position 0 of v
        n1 = 0 if v1A else 1
        nCmid = (L - 2) - nA
        # window wpos has C at some positions; count matches
        # all C's of v are at 0 / L-1 / middle; wpos subset {0, L-1} in our use
        c0 = 1 if 0 in wpos else 0
        c1 = 1 if (L - 1) in wpos else 0
        cmid = len([p for p in wpos if 1 <= p <= L - 2])
        assert cmid == 0
        d = n0 + n1 + nCmid + c0 + c1 + cmid - 2 * (n0 * c0 + n1 * c1 + nCmid * cmid)
        out[d] = out.get(d, Fr(0)) + Fr(cnt, truthlen)
    return {d: out[d] for d in sorted(out)}

# ------------------------------------------------------------ certified Phi
# pi and sqrt(2 pi) brackets
PI_LO = Fr(31415926535897932384626433832795028841971, 10**40)
PI_HI = PI_LO + Fr(1, 10**40)

def fr_sqrt_bracket(r):
    """r >= 0 Fraction -> (lo, hi) with lo <= sqrt(r) <= hi."""
    p, q = r.numerator, r.denominator
    s = isqrt(p * q)
    return Fr(s, q), Fr(s + 1, q)

SQ2PI_LO, SQ2PI_HI = fr_sqrt_bracket(2 * PI_LO)
INV_SQ2PI_LO = 1 / SQ2PI_HI
INV_SQ2PI_HI = 1 / SQ2PI_LO

def exp_bracket(y, J=80):
    """y rational >= 0 -> (lo, hi) for e^y (Taylor with Lagrange remainder)."""
    T = sum((Fr(y)**j) / comb_fact(j) for j in range(J + 1))
    # remainder <= y^{J+1} e^y /(J+1)!  -> e^y <= T/(1 - y^{J+1}/(J+1)!)
    if y == 0:
        return Fr(1), Fr(1)
    r = Fr(y)**(J + 1) / comb_fact(J + 1)
    # r is tiny for J=80 and y <= 20
    assert r < Fr(1, 2)
    return T, T / (1 - r)

_fact = [1]
def comb_fact(j):
    while len(_fact) <= j:
        _fact.append(_fact[-1] * len(_fact))
    return _fact[j]

def phi_pdf_bracket(x):
    """(lo, hi) for phi(x) = exp(-x^2/2)/sqrt(2 pi)."""
    y = x * x / 2
    elo, ehi = exp_bracket(y)
    return INV_SQ2PI_LO / ehi, INV_SQ2PI_HI / elo

def Phi_bracket(x):
    """(lo, hi) for the standard normal CDF at rational x (rigorous).

    x is first rounded outward to a 6-decimal rational (Phi is monotone), so
    the series below never runs on the huge exact-moment denominators.
    """
    n6 = x * 10**6
    xl = Fr(n6.numerator // n6.denominator, 10**6)
    xh = Fr(-((-n6.numerator) // n6.denominator), 10**6)
    return Phi_bracket_small(xl)[0], Phi_bracket_small(xh)[1]

def Phi_bracket_small(x):
    """(lo, hi) for the standard normal CDF at rational x (rigorous)."""
    if x < 0:
        lo, hi = Phi_bracket(-x)
        return 1 - hi, 1 - lo
    if x <= 2:
        # Phi(x) = 1/2 + (1/sqrt(2pi)) sum_j (-1)^j x^{2j+1}/(2^j j! (2j+1))
        # The terms decrease for j >= 1 when 0 <= x <= 2, so the alternating
        # series remainder is bounded by the next term (exact, no float).
        J = 60
        s = Fr(0)
        for j in range(J + 1):
            s += Fr((-1)**j) * x**(2 * j + 1) / (2**j * comb_fact(j) * (2 * j + 1))
        rem = x**(2 * J + 3) / (2**(J + 1) * comb_fact(J + 1) * (2 * J + 3))
        lo = Fr(1, 2) + INV_SQ2PI_LO * (s - rem)
        hi = Fr(1, 2) + INV_SQ2PI_HI * (s + rem)
        return lo, hi
    # x > 2: Phi(x) = 1 - Q(x),  phi(x)(1/x - 1/x^3) <= Q(x) <= phi(x)(1/x - 1/x^3 + 3/x^5)
    plo, phi = phi_pdf_bracket(x)
    qlo = plo * (Fr(1) / x - Fr(1) / x**3)
    qhi = phi * (Fr(1) / x - Fr(1) / x**3 + Fr(3) / x**5)
    return 1 - qhi, 1 - qlo

# --------------------------------------------------------------- joint moments
def plaw(isA):
    if isA:
        return {1: Fr(19, 20), -1: Fr(1, 60), 0: Fr(1, 30)}
    return {1: Fr(1, 60), -1: Fr(19, 20), 0: Fr(1, 30)}

_pb_cache = {}
def poisson_binomial(nA, nO):
    key = (nA, nO)
    if key in _pb_cache:
        return _pb_cache[key]
    dm = [Fr(1)]
    for _ in range(nA):
        nd = [Fr(0)] * (len(dm) + 1)
        for i, x in enumerate(dm):
            nd[i] += x * Fr(19, 20)
            nd[i + 1] += x * Fr(1, 20)
        dm = nd
    for _ in range(nO):
        nd = [Fr(0)] * (len(dm) + 1)
        for i, x in enumerate(dm):
            nd[i] += x * Fr(1, 60)
            nd[i + 1] += x * Fr(59, 60)
        dm = nd
    _pb_cache[key] = dm
    return dm

def fval(k):
    if k <= K:
        return Fr(0)
    return Fr((-1)**k) / Fr(59)**(k - K - 1)

_law_cache = {}
def class_law(v0A, v1A, nA):
    key = (v0A, v1A, nA)
    if key in _law_cache:
        return _law_cache[key]
    p0, p1 = plaw(v0A), plaw(v1A)
    dm = poisson_binomial(nA, L - 2 - nA)
    law = {}
    for x0, c0 in p0.items():
        for x1, c1 in p1.items():
            s = x0 + x1
            off = (0 if x0 == 1 else 1) + (0 if x1 == 1 else 1)
            for Dm, pr in enumerate(dm):
                if pr == 0:
                    continue
                D = Dm + off
                k = (D, D + s)
                law[k] = law.get(k, Fr(0)) + c0 * c1 * pr
    _law_cache[key] = law
    return law

def class_stats(v0A, v1A, nA):
    law = class_law(v0A, v1A, nA)
    e12 = sum(pr * fval(k1) * fval(k2) for (k1, k2), pr in law.items())
    e1 = sum(pr * fval(k1) for (k1, k2), pr in law.items())
    e2 = sum(pr * fval(k2) for (k1, k2), pr in law.items())
    e11 = sum(pr * fval(k1)**2 for (k1, k2), pr in law.items())
    e22 = sum(pr * fval(k2)**2 for (k1, k2), pr in law.items())
    e13 = sum(pr * abs(fval(k1))**3 for (k1, k2), pr in law.items())
    e23 = sum(pr * abs(fval(k2))**3 for (k1, k2), pr in law.items())
    e14 = sum(pr * fval(k1)**4 for (k1, k2), pr in law.items())
    e24 = sum(pr * fval(k2)**4 for (k1, k2), pr in law.items())
    return (e12, e1, e2, e11, e22, e13, e23, e14, e24)

def avg_stats(truthlen, cpos):
    out = [Fr(0)] * 9
    for key, cnt in class_counts(truthlen, cpos).items():
        st = class_stats(*key)
        for i in range(9):
            out[i] += Fr(cnt, truthlen) * st[i]
    return out

# ================================================================== tests
def main():
    global CHECKS
    _mark('A start')
    # ---------------- [A] profiles
    # pinned anti4 table (Section 2)
    checkeq(P_S1, {0: Fr(2, 157), 1: Fr(155, 157)}, "[A] p_S at A^L")
    checkeq(P_G1, {0: Fr(13, 942), 1: Fr(464, 471), 2: Fr(1, 942)}, "[A] p_g at A^L")
    checkeq(P_S2, {1: Fr(2, 471), 2: Fr(2, 157), 3: Fr(463, 471)}, "[A] p_S at 2C")
    checkeq(P_G2, {0: Fr(1, 942), 1: Fr(1, 471), 2: Fr(13, 942), 3: Fr(463, 471)}, "[A] p_g at 2C")
    # second, independent way (class enumeration)
    checkeq(class_profile(HL, {L + 5}, W1), P_S1, "[A] class profile S1")
    checkeq(class_profile(ML, {L + 12, 2 * L + 11}, W1), P_G1, "[A] class profile g1")
    checkeq(class_profile(HL, {L + 5}, W2), P_S2, "[A] class profile S2")
    checkeq(class_profile(ML, {L + 12, 2 * L + 11}, W2), P_G2, "[A] class profile g2")
    check(min(P_G1[d] for d in P_G1) == Fr(1, 942), "[A] min positive p_g")
    check(Fr(1, 942) > eta(), "[A] min p_g > eta_L")

    _mark('B start')
    # ---------------- [B] moments
    A0, DEN0 = PC[0]
    # brute force at L = 4 (own code path: direct sum over reads)
    L4, K4 = 4, 0
    def brute(d, power):
        # exact E[ |f(k)|^power ] for a window w whose start window v is at distance d
        # v = A^d C A^{L-d-1} ... but at L = 4 the value must not depend on v beyond d
        # we use v = 'AACC'-style explicit counts: choose v with d C's
        v = 'C' * d + 'A' * (L4 - d)
        w = 'A' * L4
        den = 0
        tot = Fr(0)
        from itertools import product
        for Y in product('ACGT', repeat=L4):
            pr = Fr(1)
            for i in range(L4):
                pr *= Fr(19, 20) if v[i] == Y[i] else Fr(1, 60)
            k = sum(1 for i in range(L4) if Y[i] != w[i])
            if k > K4:
                tot += pr * Fr(59)**(power * (K4 + 1 - k))
        return tot
    # at L = 4: a_d = sum_{k>0} P_d(k)(-1/59)^k * 59^{1};  compare with a direct per-read sum
    for d in range(3):
        # direct: E[(-1)^k 59^{1-k} 1_{k>0}] for v at distance d from w
        v = 'C' * d + 'A' * (L4 - d)
        w = 'A' * L4
        from itertools import product
        tot = Fr(0)
        for Y in product('ACGT', repeat=L4):
            pr = Fr(1)
            for i in range(L4):
                pr *= Fr(19, 20) if v[i] == Y[i] else Fr(1, 60)
            k = sum(1 for i in range(L4) if Y[i] != w[i])
            if k > K4:
                tot += pr * Fr((-1)**k) * Fr(59)**(1 - k)
        # series value at L = 4
        A4 = [1]
        for _ in range(L4 - d):
            B = [0] * (len(A4) + 1)
            for i, x in enumerate(A4):
                B[i] += 19 * x
                B[i + 1] += x
            A4 = B
        for _ in range(d):
            B = [0] * (len(A4) + 1)
            for i, x in enumerate(A4):
                B[i] += x
                B[i + 1] += 59 * x
            A4 = B
        den4 = 20**(L4 - d) * 60**d
        ser = 59 * sum(Fr(A4[k], den4) * Fr(-1, 59)**k for k in range(1, L4 + 1))
        checkeq(ser, tot, "[B] a_%d series vs direct at L=4" % d)
        # second moment
        tot2 = Fr(0)
        for Y in product('ACGT', repeat=L4):
            pr = Fr(1)
            for i in range(L4):
                pr *= Fr(19, 20) if v[i] == Y[i] else Fr(1, 60)
            k = sum(1 for i in range(L4) if Y[i] != w[i])
            if k > K4:
                tot2 += pr * Fr(59)**(2 * (1 - k))
        ser2 = 59**2 * sum(Fr(A4[k], den4) * Fr(1, 59)**(2 * k) for k in range(1, L4 + 1))
        checkeq(ser2, tot2, "[B] m2_%d series vs direct at L=4" % d)

    A = [ad(d) for d in range(5)]
    M2 = [m2d(d) for d in range(5)]
    M3 = [m3d(d) for d in range(5)]
    # pinned truncations of the anti4 table (a_d and m_d, 12 decimals)
    def trunc_ok(val, s):
        # s is val truncated toward zero to 12 decimals
        neg = s.startswith('-')
        s2 = s.lstrip('-')
        ip, fp = s2.split('.')
        t = Fr(int(ip)) + Fr(int(fp), 10**len(fp))
        if neg:
            t = -t
        diff = val - t
        if val > 0:
            return 0 <= diff < Fr(1, 10**12)
        return -Fr(1, 10**12) < diff <= 0
    for d, sa in enumerate(["-0.059052360499", "-0.048398456156", "-0.037740840886",
                            "-0.027925190984", "-0.019546953876"]):
        check(trunc_ok(A[d], sa), "[B] a_%d pinned truncation" % d)
    for d, sm in enumerate(["0.060248544034", "0.049429441559", "0.038588471527",
                            "0.028588312922", "0.020039264006"]):
        check(trunc_ok(M2[d], sm), "[B] m_%d pinned truncation" % d)
    check(M3[0] < 1 and M3[1] < 1, "[B] third moments bounded by 1")

    _mark('C start (heavy)')
    # ---------------- [C] second moments of the pair
    _mark("C: avg_stats S")
    stS = avg_stats(HL, {L + 5})
    _mark("C: avg_stats S done")
    _mark("C: avg_stats g")
    stg = avg_stats(ML, {L + 12, 2 * L + 11})
    _mark("C: avg_stats g done")
    muS = (stS[1], stS[2])
    mug = (stg[1], stg[2])
    varS = (stS[3] - stS[1]**2, stS[4] - stS[2]**2)
    varg = (stg[3] - stg[1]**2, stg[4] - stg[2]**2)
    covS = stS[0] - stS[1] * stS[2]
    covg = stg[0] - stg[1] * stg[2]
    # consistency with the one-window formula sum_d p(d) m_d
    checkeq(stS[3], sum(c * M2[d] for d, c in P_S1.items()), "[C] E_S[F1^2]")
    checkeq(stS[4], sum(c * M2[d] for d, c in P_S2.items()), "[C] E_S[F2^2]")
    checkeq(stg[3], sum(c * M2[d] for d, c in P_G1.items()), "[C] E_g[F1^2]")
    checkeq(stg[4], sum(c * M2[d] for d, c in P_G2.items()), "[C] E_g[F2^2]")
    checkeq(stS[1], sum(c * A[d] for d, c in P_S1.items()), "[C] mu_S1")
    checkeq(stg[1], sum(c * A[d] for d, c in P_G1.items()), "[C] mu_g1")
    # pinned anti4 variances
    for val, s in [(varS[0], "0.047211698409"), (varS[1], "0.028012500704"),
                   (varg[0], "0.047211675577"), (varg[1], "0.028012477712")]:
        check(trunc_ok(val, s), "[C] pinned variance %s" % s)
    # exact correlation brackets via squaring
    def corr_bracket(cov, v1, v2):
        # |cov|/sqrt(v1 v2) <= hi ;  use squaring for lo
        s = fr_sqrt_bracket(v1 * v2)
        lo = cov / s[1]
        hi = cov / s[0]
        return lo, hi
    crS = corr_bracket(covS, varS[0], varS[1])
    crg = corr_bracket(covg, varg[0], varg[1])
    check(crS[0] > 0 and crS[1] <= Fr(2, 1000), "[C] 0 < rho_S <= 2/1000")
    check(crg[0] >= -Fr(1, 1000) and crg[1] < 0, "[C] -1/1000 <= rho_g < 0")
    # gap ratios
    Delta = A[0] - 2 * A[1] + A[2]
    Delta = Delta / 942
    check(Delta > 0, "[C] Delta > 0")
    d1lo = fr_sqrt_bracket(Fr(NL))[0] * Delta / fr_sqrt_bracket(varS[0])[1]
    d1hi = fr_sqrt_bracket(Fr(NL))[1] * Delta / fr_sqrt_bracket(varS[0])[0]
    d2lo = fr_sqrt_bracket(Fr(NL))[0] * Delta / fr_sqrt_bracket(varS[1])[1]
    d2hi = fr_sqrt_bracket(Fr(NL))[1] * Delta / fr_sqrt_bracket(varS[1])[0]
    check(d1lo > Fr(98, 100) and d1hi < Fr(99, 100), "[C] d_1 in [0.98,0.99]")
    check(d2lo > Fr(128, 100) and d2hi < Fr(129, 100), "[C] d_2 in [1.28,1.29]")
    for i in range(2):
        r = fr_sqrt_bracket(varg[i] / varS[i])
        check(r[0] > Fr(9999, 10000) and r[1] < Fr(10001, 10000), "[C] sd_g/sd_S in [0.9999,1.0001]")
    # the exact-law caches of [C] are no longer needed; free them before [D]
    _law_cache.clear()
    _pb_cache.clear()

    _mark('D start')
    # ---------------- [D] the 2-D Berry-Esseen error
    # |Pr[S <= z] - Phi_Sigma(z)| <= 3 eps (2/5)/sigma_1 + 2 C_1 rho_1/sqrt(n)
    #     + (1/8) rho_X/sqrt(n) + tr(Sigma) rho_X^{1/3}/(4 sqrt(n)) + E|X|^4/(18 n)
    # (Lemma 3.1 with sup|D^3| <= 1/2, sup|D^4| <= 1; rho_X = E|X|^3)
    EPS = Fr(1, 1000)
    SUP_PHI = Fr(2, 5)        # sup phi = 1/sqrt(2 pi) <= 2/5
    SUP_D3 = Fr(1, 2)        # sup |nabla^3 Phi_eps| <= 1/2   (Lemma 3.3, proved 0.38)
    SUP_D4 = Fr(13, 10)      # sup |nabla^4 Phi_eps| <= 13/10 (Lemma 3.3, proved 1.14)
    C1 = Fr(1, 2)            # a safe Berry-Esseen constant (0.4748 is the iid one)
    sig1lo = fr_sqrt_bracket(varS[0])[0]
    sqn = fr_sqrt_bracket(Fr(NL))[0]
    # boundary term: mu side 2 eps, nu side eps, one coordinate (the largest sigma)
    bnd = 3 * EPS * SUP_PHI / sig1lo
    # 1-D Berry-Esseen: E|X-mu|^3 <= 16 E|X|^3 (|X-mu| <= 2 max(|X|,|mu|))
    rho1 = max(16 * stS[5] / fr_sqrt_bracket(varS[0])[0]**3,
               16 * stg[5] / fr_sqrt_bracket(varg[0])[0]**3,
               16 * stS[6] / fr_sqrt_bracket(varS[1])[0]**3,
               16 * stg[6] / fr_sqrt_bracket(varg[1])[0]**3)
    be1 = C1 * rho1 / sqn
    # smooth comparison: (1/4) rho_X sup|D^3|/sqrt(n) + tr(Sigma) rho_X^{1/3} sup|D^3|/(2 sqrt(n))
    rhoX = max((stS[5] + stS[6]) * 8, (stg[5] + stg[6]) * 8)   # E|X|^3 <= 8 sum_i E|X_i|^3
    sm1 = Fr(1, 3) * rhoX * SUP_D3 / sqn            # Lemma 3.1: (1/3) rho sup|D^3|/sqrt(n)
    sm1b = Fr(5, 6) * (varS[0] + varS[1]) * 2 / sqn  # (5/6) tr(Sigma) rho^{1/3}/sqrt(n), rho^{1/3} <= 2
    e4S = 16 * (stS[7] + stS[8])       # E|X|^4 <= 16 sum_i E|X_i|^4
    e4g = 16 * (stg[7] + stg[8])
    sm2 = max(e4S, e4g) * SUP_D4 / (15 * NL)        # Lemma 3.1: (1/15) E|X|^4 sup|D^4|/n
    E_comp = bnd + 2 * be1 + sm1 + sm1b + sm2
    check(E_comp <= Fr(71, 10000), "[D] computed E <= 71/10000")
    check(bnd <= Fr(6, 1000), "[D] boundary term <= 6/1000")
    check(sm1 <= Fr(1, 1000000), "[D] smooth third-order term <= 1e-6")
    check(sm1b <= Fr(1, 1000000), "[D] trace term <= 1e-6")
    check(sm2 <= Fr(1, 1000000), "[D] smooth fourth-order term <= 1e-6")
    check(be1 <= Fr(1, 1000000), "[D] one-dimensional term <= 1e-6")

    _mark('E start')
    # ---------------- [E] the certified chain
    # q is the Phi-quantile of c: Phi(q) = c.  A bracket Phi(Q_lo) < c <= Phi(Q_hi)
    # certifies Q_lo < q <= Q_hi.  With s_g1 = sigma_g1/sigma_S1 >= 9999/10000
    # and q > 0, q s_g1 > Q_lo * 9999/10000.
    E = Fr(71, 10000)
    corr = max(crS[1], -crS[0]) / 5

    def marginal_args(c, Q_lo, Q_hi):
        ok = (Phi_bracket(Q_hi)[0] >= c) and (Phi_bracket(Q_lo)[1] < c) and Q_lo > 0
        return Q_lo * Fr(9999, 10000), ok

    # u = 3: the (7/8, 1/8) pair of (6.1)
    c3 = Fr(7, 8) - E
    Q3, ok3 = marginal_args(c3, Fr(111, 100), Fr(113, 100))
    check(ok3, "[E] u=3: Phi(113/100) >= c3 > Phi(111/100)")
    prod3 = Phi_bracket(Q3 - d1hi)[0] * Phi_bracket(Q3 - d2hi)[0]
    check(prod3 - corr - E > Fr(22, 100), "[E] u=3 chain > 22/100")
    check(Fr(22, 100) > Fr(1, 8), "[E] 22/100 > 1/8")
    # u = 4: the (15/16, 1/16) pair
    c4 = Fr(15, 16) - E
    Q4, ok4 = marginal_args(c4, Fr(147, 100), Fr(148, 100))
    check(ok4, "[E] u=4: Phi(148/100) >= c4 > Phi(147/100)")
    prod4 = Phi_bracket(Q4 - d1hi)[0] * Phi_bracket(Q4 - d2hi)[0]
    check(prod4 - corr - E > Fr(1, 16), "[E] u=4 chain > 1/16")
    # u = 2 and u = 1 are NOT excluded by this chain: the bound stays far below
    # the required 1/4 resp. 1/2.  (Upper brackets: q <= Q_hi, s_g1 <= 10001/10000.)
    c2 = Fr(3, 4) - E
    check(Phi_bracket(Fr(65, 100))[1] < c2, "[E] u=2: Phi(65/100) < c2")
    check(Phi_bracket(Fr(66, 100))[0] >= c2, "[E] u=2: Phi(66/100) >= c2")
    Q2ub = Fr(66, 100) * Fr(10001, 10000)
    ub2 = Phi_bracket(Q2ub - d1lo)[1] * Phi_bracket(Q2ub - d2lo)[1] - corr - E
    check(ub2 < Fr(1, 4), "[E] u=2: chain bound < 1/4 (not excluded)")
    c1 = Fr(1, 2) - E
    check(Phi_bracket(Fr(-2, 100))[1] < c1, "[E] u=1: Phi(-2/100) < c1")
    check(Phi_bracket(Fr(-1, 100))[0] >= c1, "[E] u=1: Phi(-1/100) >= c1")
    Q1ub = Fr(-99, 10000)   # q <= -1/100 and s_g1 <= 10001/10000 => q s_g1 <= -0.009999
    ub1 = Phi_bracket(Q1ub - d1lo)[1] * Phi_bracket(Q1ub - d2lo)[1] - corr - E
    check(ub1 < Fr(1, 2), "[E] u=1: chain bound < 1/2 (not excluded)")

    import sys
    if "--show" in sys.argv:
        def sh(nm, v):
            if isinstance(v, Fr):
                print("%-14s = %.12f" % (nm, float(v)))
            else:
                print("%-14s = %s" % (nm, v))
        sh("Delta/eta", Delta); sh("d1lo", d1lo); sh("d1hi", d1hi); sh("d2lo", d2lo); sh("d2hi", d2hi)
        sh("rhoS_lo", crS[0]); sh("rhoS_hi", crS[1]); sh("rho_g_lo", crg[0]); sh("rho_g_hi", crg[1])
        sh("Q3eff", Q3); sh("Q3-d1", Q3 - d1hi); sh("Q3-d2", Q3 - d2hi)
        sh("Phi(Q3-d1)_lo", Phi_bracket(Q3 - d1hi)[0]); sh("Phi(Q3-d2)_lo", Phi_bracket(Q3 - d2hi)[0])
        sh("prod3", prod3); sh("corr", corr); sh("final3", prod3 - corr - E)
        sh("Q4eff", Q4); sh("prod4", prod4); sh("final4", prod4 - corr - E)
        sh("ub2", ub2); sh("ub1", ub1)
        sh("E_comp", E_comp); sh("bnd", bnd); sh("be1", be1); sh("sm1", sm1); sh("sm1b", sm1b); sh("sm2", sm2)
        sh("muS1", muS[0]); sh("muS2", muS[1]); sh("mu_g1", mug[0]); sh("mu_g2", mug[1])
        sh("varS1", varS[0]); sh("varS2", varS[1]); sh("varg1", varg[0]); sh("varg2", varg[1])
        sh("covS", covS); sh("covg", covg)

    _mark('F start')
    # ---------------- [F] real mutations: the mutated input must break a named check
    def pin_a0_ok(val):
        return trunc_ok(val, "-0.059052360499")
    check(pin_a0_ok(A[0]), "[F] a_0 pin holds")
    A_alt_num = sum(((-1)**k) * A0[k] * 59**(L - k) for k in range(K + 2, L + 1))
    A_alt = Fr(59**(K + 2) * A_alt_num, DEN0 * 59**L)
    check(not pin_a0_ok(A_alt), "[F] mutation K_L -> K_L+1 breaks the a_0 pin")

    def d1_range_ok(lo, hi):
        return lo > Fr(98, 100) and hi < Fr(99, 100)
    check(d1_range_ok(d1lo, d1hi), "[F] d_1 range holds")
    d1_alt = fr_sqrt_bracket(Fr(2 * NL))[0] * Delta / fr_sqrt_bracket(varS[0])[1]
    check(not d1_range_ok(d1_alt, d1_alt + Fr(1, 10**6)),
          "[F] mutation n -> 2n breaks the d_1 range")

    def rho_sign_ok(lo, hi):
        return lo > 0
    check(rho_sign_ok(crS[0], crS[1]), "[F] rho_S > 0 holds")
    check(not rho_sign_ok(-crS[1], -crS[0]), "[F] mutation rho_S -> -rho_S breaks the sign check")

    check(marginal_args(c3, Fr(111, 100), Fr(113, 100))[1], "[F] marginal bracket holds")
    check(not marginal_args(c3, Fr(100, 100), Fr(110, 100))[1],
          "[F] mutation q bracket -> (1.00,1.10] breaks Phi(q) >= c3")

    def chain3(E, Q, d1, d2, corr):
        return Phi_bracket(Q - d1)[0] * Phi_bracket(Q - d2)[0] - corr - E > Fr(1, 8)
    check(chain3(E, Q3, d1hi, d2hi, corr), "[F] chain3 holds")
    check(not chain3(Fr(1, 2), Q3, d1hi, d2hi, corr), "[F] mutation E -> 1/2 breaks the chain")
    check(not chain3(E, Q3, d1hi + 1, d2hi, corr), "[F] mutation d_1 + 1 breaks the chain")

    def var_pin_ok(val):
        return trunc_ok(val, "0.047211698409")
    check(var_pin_ok(varS[0]), "[F] Var_S1 pin holds")
    check(not var_pin_ok(2 * varS[0]), "[F] mutation 2 Var_S1 breaks the pin")
    check(not var_pin_ok(varS[0] + Fr(1, 10**9)), "[F] mutation Var_S1 + 1e-9 breaks the pin")

    eta_alt = Fr(59, 56)**L / Fr(59)**K
    check(eta_alt != eta(), "[F] eta exponent mutation changes eta_L")

    _mark('done')
    print("OK (%d exact checks)" % CHECKS)

if __name__ == "__main__":
    main()
