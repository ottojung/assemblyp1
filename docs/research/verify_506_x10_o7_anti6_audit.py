#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-anti6-506.md (O7 anti6, issue #506).

Written from scratch for the audit: no code is shared with
verify_506_x10_o7_anti6.py or with any other 506 verifier.  Standard library
only; exact integers and Fractions; no randomness; no floating point in any
decision (floats appear only in --show output).

What is checked:
  [A] constants L = 465, K_L = 18, B_L = 942, n_L, eta_L and 1/942 > eta_L;
  [B] the eight window profiles by direct start-window scan;
  [C] the per-read atoms a_d, m_d by exact integer sums, pinned;
  [D] Delta ledger x, y at all window types, pinned;
  [E] exact variances/covariances of the four windows, correlation
      brackets, and s_g in [0.9999, 1.0001];
  [F] every constant of the two-dimensional Berry-Esseen bound and
      E_12, E_34 pins;
  [G] the four-coordinate chain: q = 1.12, pair bounds, union bound;
  [H] sup Gap >= 1/2 at z = (-43/125, 181/500);
  [I] honest non-exclusions u = 2, 1;
  [J] brute force at L = 4 (profiles and joint second moments over all
      4^4 reads);
  [K] the exact-variance certificate sweep L = 4..600 (range [4,464],
      single failure at 465, recovery at 466);
  [M] real mutations, each fed back into a named check.

Usage: python3 verify_506_x10_o7_anti6_audit.py [--show] [--no-sweep]
"""

import itertools
import math
import sys
from fractions import Fraction as F

L = 465
K = L // 25                      # 18
HS = L + 6                       # 471
HG = 2 * L + 12                  # 942
BL = 2 * L + 12
NL = 4 * BL ** 4 * (BL + 3)       # n_L at C0 = 1
C1 = F(4748, 10000)               # Shevtsova constant
EPS = F(1, 1000)

CHECKS = []
SHOW = "--show" in sys.argv

# pi in [PI_LO, PI_HI] (15 digits, known bounds of the constant)
PI_LO = F(314159265358979, 10 ** 14)
PI_HI = F(314159265358980, 10 ** 14)


def ok(cond, name):
    if not cond:
        raise SystemExit("FAIL: " + name)
    CHECKS.append(name)


def trunc(x, nd=12):
    """Truncation of x towards zero at nd digits, as an integer."""
    s = 10 ** nd
    v = x * s
    if v >= 0:
        return v.numerator // v.denominator
    return -((-v.numerator) // v.denominator)


def pin(x, shown, nd=12):
    ok(trunc(x, nd) == trunc(F(shown), nd), "pin " + shown)


# ---------------------------------------------------------------- sqrt / Phi
def sqrt_br(x, digits=48):
    """(lo, hi) with lo^2 <= x <= hi^2, x >= 0."""
    x = F(x)
    if x < 0:
        raise ValueError
    if x == 0:
        return F(0), F(0)
    p = 10 ** digits
    q = (x.numerator * p * p) // x.denominator
    s = math.isqrt(q)
    lo, hi = F(s, p), F(s + 1, p)
    while lo * lo > x:
        lo -= F(1, p)
    while hi * hi < x:
        hi += F(1, p)
    return lo, hi


_inv_lo, _inv_hi = None, None


def inv_sqrt_2pi_br():
    global _inv_lo, _inv_hi
    if _inv_lo is None:
        slo, _ = sqrt_br(2 * PI_LO)
        _, shi = sqrt_br(2 * PI_HI)
        _inv_lo, _inv_hi = 1 / shi, 1 / slo
    return _inv_lo, _inv_hi


def Phi_br(t):
    """Certified (lo, hi) for Phi(t)."""
    t = F(t)
    if t < 0:
        lo, hi = Phi_br(-t)
        return 1 - hi, 1 - lo
    if t == 0:
        return F(1, 2), F(1, 2)
    if t > 4:
        ilo, ihi = inv_sqrt_2pi_br()
        # 1 - Phi(t) <= phi(t)/t <= (1/sqrt(2 pi))/t
        return 1 - ihi / t, F(1)
    # Phi(t) - 1/2 = (1/sqrt(2 pi)) sum_n (-1)^n term_n,
    # term_n = t^(2n+1)/(2^n n! (2n+1))
    term = t
    S = term
    prev = None
    n = 0
    nmin = int(t * t / 2) + 2
    while True:
        n += 1
        term = term * t * t / (2 * n) * F(2 * n - 1, 2 * n + 1)
        prev = S
        S = S + (-F(1) if n % 2 else F(1)) * term
        if n >= nmin and term < F(1, 10 ** 55):
            break
    slo, shi = min(prev, S), max(prev, S)
    ilo, ihi = inv_sqrt_2pi_br()
    cands = (ilo * slo, ilo * shi, ihi * slo, ihi * shi)
    return F(1, 2) + min(cands), F(1, 2) + max(cands)


# ---------------------------------------------------------------- per-read law
_POLY = {}


def poly_d(n, d):
    """Integer coefficients of (19+x)^n (1+59x)^d."""
    key = (n, d)
    if key in _POLY:
        return _POLY[key]
    a = [math.comb(n, i) * 19 ** (n - i) for i in range(n + 1)]
    for _ in range(d):
        b = [0] * (len(a) + 1)
        for i, c in enumerate(a):
            b[i] += c
            b[i + 1] += 59 * c
        a = b
    _POLY[key] = a
    return a


def ad_md(d, Lv=None, Kv=None):
    """Exact (a_d, m_d) at read length Lv (default L)."""
    Lv = L if Lv is None else Lv
    Kv = Lv // 25 if Kv is None else Kv
    n = Lv - d
    Nk = poly_d(n, d)
    den = 20 ** n * 60 ** d
    sa = 0
    pw = 1
    for k in range(Lv, Kv, -1):
        c = Nk[k]
        if k % 2:
            c = -c
        sa += c * pw
        pw *= 59
    a = F(sa, den * 59 ** (Lv - Kv - 1))
    sm = 0
    pw = 1
    for k in range(Lv, Kv, -1):
        sm += Nk[k] * pw
        pw *= 59 * 59
    m = F(sm, den * 59 ** (2 * (Lv - Kv - 1)))
    return a, m


def profile_at(h, cpos, W, Lv=None):
    Lv = L if Lv is None else Lv
    cnt = {}
    for s in range(h):
        V = {(c - s) % h for c in cpos}
        V = {i for i in V if i < Lv}
        d = len(V ^ W)
        cnt[d] = cnt.get(d, 0) + 1
    return {d: F(c, h) for d, c in cnt.items()}


def truth(which, Lv=None):
    Lv = L if Lv is None else Lv
    if which == "S":
        return Lv + 6, {Lv + 5}
    return 2 * Lv + 12, {Lv + 12, 2 * Lv + 11}


def profile(which, W, Lv=None):
    h, cpos = truth(which, Lv)
    return profile_at(h, cpos, W, Lv)


# ---------------------------------------------------------------- joint moment
def joint_second(which, w, wp, Lv=None, Kv=None):
    """Exact E_x[F_w F_wp] in eta^2 units."""
    Lv = L if Lv is None else Lv
    Kv = Lv // 25 if Kv is None else Kv
    h, cpos = truth(which, Lv)
    special = sorted(set(w) | set(wp))
    sset = set(special)
    classes = {}
    for s in range(h):
        vpat = tuple((s + i) % h in cpos for i in special)
        nC = sum(1 for i in range(Lv) if i not in sset and (s + i) % h in cpos)
        classes[(vpat, nC)] = classes.get((vpat, nC), 0) + 1
    c = F(-1, 59)
    Q = c * c
    total = F(0)
    for (vpat, nC), mult in classes.items():
        nA = Lv - len(special) - nC
        spec = {(0, 0): F(1)}
        for i, vc in zip(special, vpat):
            vi = "C" if vc else "A"
            wi = "C" if i in w else "A"
            wpi = "C" if i in wp else "A"
            law = {}
            for r in "ACGT":
                pr = F(19, 20) if r == vi else F(1, 60)
                key = (int(r != wi), int(r != wpi))
                law[key] = law.get(key, F(0)) + pr
            ns = {}
            for (x1, x2), px in spec.items():
                for (u1, u2), pu in law.items():
                    ns[(x1 + u1, x2 + u2)] = ns.get((x1 + u1, x2 + u2), F(0)) + px * pu
            spec = ns
        dA = [math.comb(nA, i) * F(1, 20) ** i * F(19, 20) ** (nA - i) for i in range(nA + 1)]
        dC = [math.comb(nC, j) * F(59, 60) ** j * F(1, 60) ** (nC - j) for j in range(nC + 1)]
        D = {}
        for i, pi in enumerate(dA):
            if pi == 0:
                continue
            for j, pj in enumerate(dC):
                if pj:
                    D[i + j] = D.get(i + j, F(0)) + pi * pj
        tmax = max(D)
        tail = [F(0)] * (tmax + 2)
        for t in range(tmax, -1, -1):
            tail[t] = tail[t + 1] + D.get(t, F(0)) * Q ** t
        val = F(0)
        for (a1, a2), pa in spec.items():
            j = max(Kv + 1 - a1, Kv + 1 - a2, 0)
            if j <= tmax + 1:
                val += pa * c ** (a1 + a2) * tail[j]
        total += mult * val
    return F(59) ** (2 * Kv + 2) * total / h


# ---------------------------------------------------------------- main blocks
def main():
    global L, K, HS, HG, BL, NL
    do_sweep = "--no-sweep" not in sys.argv

    W1 = frozenset()
    W2 = frozenset({0, L - 1})
    W3 = frozenset({0})
    W4 = frozenset({L - 1})
    WM = frozenset({L // 2})

    AD = {}
    MD = {}
    for d in range(5):
        AD[d], MD[d] = ad_md(d)

    def mean(which, W):
        return sum(p * AD[d] for d, p in profile(which, W).items())

    def var(which, W):
        p = profile(which, W)
        return sum(p[d] * MD[d] for d in p) - mean(which, W) ** 2

    eta = F(59, 56) ** L / F(59) ** (K + 1)

    # [A] constants
    ok(K == 18 and HS == 471 and HG == 942 and BL == 942, "L = 465 constants")
    ok(NL == 2976428202914880, "n_L pin")
    pin(eta, "0.0000000000000000000000078", 25)
    ok(F(1, 942) > eta, "min p_g > eta_L")

    # [B] profiles by direct scan
    PROF = {
        ("S", "A"): (F(2, 157), F(155, 157)),
        ("g", "A"): (F(13, 942), F(464, 471), F(1, 942)),
        ("S", "2C"): (F(0), F(2, 471), F(2, 157), F(463, 471)),
        ("g", "2C"): (F(1, 942), F(1, 471), F(13, 942), F(463, 471)),
        ("S", "end"): (F(1, 471), F(2, 157), F(464, 471)),
        ("g", "end"): (F(1, 942), F(7, 471), F(309, 314)),
        ("S", "mid"): (F(1, 471), F(2, 157), F(464, 471)),
        ("g", "mid"): (F(1, 471), F(13, 942), F(463, 471), F(1, 942)),
    }
    WINS = {"A": W1, "2C": W2, "end": W3, "mid": WM}
    for (which, name), tup in PROF.items():
        got = tuple(profile(which, WINS[name]).get(d, F(0)) for d in range(len(tup)))
        ok(got == tup, "profile %s %s" % (which, name))
    ok(profile("S", W4) == profile("S", W3), "w4 endpoint profile S")
    ok(profile("g", W4) == profile("g", W3), "w4 endpoint profile g")

    # [C] atoms
    ASHOW = ["-0.059052360499", "-0.048398456156", "-0.037740840886",
             "-0.027925190984", "-0.019546953876"]
    MSHOW = ["0.060248544034", "0.049429441559", "0.038588471527",
             "0.028588312922", "0.020039264006"]
    for d in range(5):
        pin(AD[d], ASHOW[d])
        pin(MD[d], MSHOW[d])

    # [D] Delta ledger
    x = (AD[0] - 2 * AD[1] + AD[2]) / 942
    y = -(AD[1] - 2 * AD[2] + AD[3]) / 942
    ok(x > 0 and y > 0, "x, y > 0")
    pin(x, "0.000000003939")
    pin(y, "0.000000893806")
    pin(y / x, "226.888169703", 9)
    for W in (W1, W2):
        ok(mean("g", W) - mean("S", W) == x, "Delta = +x")
    for W in (W3, W4):
        ok(mean("g", W) - mean("S", W) == -x, "Delta = -x")
    ok(mean("g", WM) - mean("S", WM) == -y, "Delta = -y middle")

    # [E] variances, covariances, correlations, scale ratios
    VS1, VS2 = var("S", W1), var("S", W2)
    VG1, VG2 = var("g", W1), var("g", W2)
    VS3 = var("S", W3)
    VG3 = var("g", W3)
    pin(VS1, "0.047211698409")
    pin(VS2, "0.028012500704")
    pin(VG1, "0.047211675577")
    pin(VG2, "0.028012477712")
    pin(VS3, "0.037334493455")
    pin(VG3, "0.037334516370")
    CS12 = joint_second("S", W1, W2) - mean("S", W1) * mean("S", W2)
    CG12 = joint_second("g", W1, W2) - mean("g", W1) * mean("g", W2)
    CS34 = joint_second("S", W3, W4) - mean("S", W3) * mean("S", W4)
    CG34 = joint_second("g", W3, W4) - mean("g", W3) * mean("g", W4)
    pin(CS12, "0.000059226930")
    pin(-CG12, "0.000032876380")
    pin(CS34, "0.033678921990")
    pin(CG34, "0.033771025304")
    ok(CS12 > 0 and CS34 > 0, "rho_S >= 0 at both pairs")
    ok(CS34 / VS3 >= F(9, 10), "rho_S(w3,w4) >= 9/10")
    ok(CS12 / VS1 <= F(2, 1000), "rho_S(w1,w2) <= 2/1000")
    ok(-F(1, 1000) <= CG12 / VG1 <= 0, "rho_g(w1,w2) in [-1/1000,0]")
    ok(VS1 * VS2 - CS12 ** 2 > 0, "det Sigma_S(12) > 0")
    ok(VG1 * VG2 - CG12 ** 2 > 0, "det Sigma_g(12) > 0")
    ok(VS3 * VS3 - CS34 ** 2 > 0, "det Sigma_S(34) > 0")
    ok(VG3 * VG3 - CG34 ** 2 > 0, "det Sigma_g(34) > 0")
    for W in (W1, W2, W3, W4):
        slo, shi = sqrt_br(var("S", W))
        glo, ghi = sqrt_br(var("g", W))
        ok(glo / shi >= F(9999, 10000) and ghi / slo <= F(10001, 10000),
           "s_g in [0.9999,1.0001]")

    # [F] Berry-Esseen constants
    def abs_moment(which, W, power):
        p = profile(which, W)
        mu = mean(which, W)
        tot = F(0)
        for d, pr in p.items():
            if pr == 0:
                continue
            Nk = poly_d(L - d, d)
            den = 20 ** (L - d) * 60 ** d
            for k in range(K + 1, L + 1):
                if Nk[k]:
                    f = F((-1) ** k * 59 ** (K + 1 - k))
                    tot += pr * F(Nk[k], den) * abs(f - mu) ** power
        return tot

    def be_err(Wa, Wb, which):
        va, vb = var(which, Wa), var(which, Wb)
        s1 = sqrt_br(va)[0]
        e3a, e4a = abs_moment(which, Wa, 3), abs_moment(which, Wa, 4)
        e3b, e4b = abs_moment(which, Wb, 3), abs_moment(which, Wb, 4)
        rho1 = e3a / s1 ** 3
        rho = 4 * (e3a + e3b)
        rho4 = 8 * (e4a + e4b)
        tr = va + vb
        sn = sqrt_br(F(NL))[0]
        ok(rho <= 8, "rho <= 8")
        return (3 * EPS * F(2, 5) / s1 + 2 * C1 * rho1 / sn + F(1, 6) * rho / sn
                + F(5, 12) * tr * 2 / sn + F(13, 75) * rho4 / NL)

    E12 = max(be_err(W1, W2, "S"), be_err(W1, W2, "g"))
    E34 = max(be_err(W3, W4, "S"), be_err(W3, W4, "g"))
    ok(E12 <= F(7, 1000), "E12 <= 7/1000")
    ok(E34 <= F(7, 1000), "E34 <= 7/1000")
    pin(E12, "0.005522839275")
    pin(E34, "0.006210578931")
    if SHOW:
        print("E12 <=", float(E12), "E34 <=", float(E34))

    # [G] the four-coordinate chain
    def d_br(W):
        delta = mean("g", W) - mean("S", W)
        snlo, snhi = sqrt_br(F(NL))
        slo, shi = sqrt_br(var("S", W))
        vals = [snlo * delta / shi, snhi * delta / shi,
                snlo * delta / slo, snhi * delta / slo]
        return min(vals), max(vals)

    def s_lo(W):
        return sqrt_br(var("g", W) / var("S", W))[0]

    def chain(Wa, Wb, E):
        c = F(7, 8) - E
        q = None
        for cand in (F(115, 100), F(114, 100), F(113, 100), F(112, 100), F(111, 100)):
            if Phi_br(cand)[1] <= c:
                q = cand
                break
        ok(q is not None, "q exists")
        ok(q >= F(112, 100), "q >= 1.12")
        da, db = d_br(Wa), d_br(Wb)
        pa = Phi_br(q * s_lo(Wa) - da[1])[0]
        pb = Phi_br(q * s_lo(Wb) - db[1])[0]
        return pa * pb - E, (da, db)

    b12, d12 = chain(W1, W2, E12)
    b34, d34 = chain(W3, W4, E34)
    ok(b12 >= F(22, 100), "Pr_S[w1,w2] >= 22/100")
    ok(b34 >= F(96, 100), "Pr_S[w3,w4] >= 96/100")
    # displayed values are checked as lower bounds: the packet's Phi bracket
    # uses a coarse pi bracket and is slightly weaker than the exact one here.
    ok(trunc(b12) >= trunc(F("0.234524347211")), "display b12 >= 0.234524347211")
    ok(trunc(b34) >= trunc(F("0.968358378796")), "display b34 >= 0.968358378796")
    ub = b12 + b34 - 1
    ok(ub > F(1, 8), "union bound > 1/8")
    ok(trunc(ub) >= trunc(F("0.202882726007")), "display union >= 0.202882726007")
    for name, br in (("d1", d12[0]), ("d2", d12[1]), ("d34", d34[0])):
        ok(trunc(br[0]) == trunc(br[1]), "d bracket pin " + name)
    pin(d12[0][0], "0.989132261753")
    pin(d12[1][0], "1.284112989096")
    pin(d34[0][0], "-1.112305404952")
    if SHOW:
        print("b12 >=", float(b12), "b34 >=", float(b34), "union >=", float(ub))

    # [H] sup Gap >= 1/2
    Z1, Z2 = -F(43, 125), F(181, 500)
    RHS_HI = CS12 / VS1          # exact upper bound of rho_S(w1,w2)
    RHG_LO = CG12 / VG1          # exact lower bound of rho_g(w1,w2) (negative)
    ok(RHS_HI < F(1, 2) and -RHG_LO < F(1, 2), "|rho| <= 1/2 for the comparison")

    def gap_bound(z1, z2, E):
        phis = []
        for W, z in ((W1, z1), (W2, z2)):
            dlo, _ = d_br(W)
            ok(dlo - z > 0, "a numerator positive")
            a_lo = (dlo - z) / sqrt_br(var("g", W) / var("S", W))[1]
            phis.append(Phi_br(a_lo)[0])
        h1, h2 = Phi_br(-z1)[1], Phi_br(-z2)[1]
        lo_g = phis[0] * phis[1] - (-RHG_LO) / 5 - E
        hi_S = h1 * h2 + RHS_HI / 5 + E
        return lo_g - hi_S

    gb = gap_bound(Z1, Z2, E12)
    ok(gb > F(1, 2), "sup Gap >= 1/2")
    ok(trunc(gb) >= trunc(F("0.507530767121")), "display Gap >= 0.507530767121")
    ok(not (gap_bound(Z1 + 1, Z2, E12) > F(1, 2)), "mutation z1+1 kills Gap")
    ok(not (gap_bound(Z1, Z2, F(1, 2)) > F(1, 2)), "mutation E=1/2 kills Gap")

    # [I] weaker pairs are not excluded
    def q_lower(c, E):
        target = c - E
        lo, hi = F(-2), F(2)
        ok(Phi_br(lo)[1] <= target < Phi_br(hi)[0], "q bracket")
        for _ in range(12):
            mid = (lo + hi) / 2
            if Phi_br(mid)[1] <= target:
                lo = mid
            else:
                hi = mid
        return lo

    def union_u(c):
        tot = F(0)
        for Wa, Wb, E in ((W1, W2, E12), (W3, W4, E34)):
            q = q_lower(c, E)
            prod = F(1)
            for W in (Wa, Wb):
                dlo, dhi = d_br(W)
                prod *= Phi_br(q * s_lo(W) - dhi)[0]
            tot += prod
        return tot - 1

    U2 = union_u(F(3, 4))
    U1 = union_u(F(1, 2))
    ok(U2 < F(1, 4), "u=2 not excluded")
    ok(U1 < F(1, 2), "u=1 not excluded")
    if SHOW:
        print("u=2 bound", float(U2), " u=1 bound", float(U1))

    # [J] brute force at L = 4
    brute(4)

    # [K] the exact-variance certificate sweep
    if do_sweep:
        sweep()

    # [M] mutations
    mutations(W1, W2, W3, W4, AD, MD)

    print("OK (%d exact checks)" % len(CHECKS))


# ---------------------------------------------------------------- brute force
def brute(Lv):
    global L, K
    Ls, Ks = L, K
    L, K = Lv, Lv // 25
    try:
        for which in ("S", "g"):
            h, cpos = truth(which, Lv)
            starts = []
            for s in range(h):
                starts.append("".join("C" if (s + i) % h in cpos else "A" for i in range(Lv)))
            for Ws in (frozenset(), frozenset({Lv - 1}), frozenset({0, Lv - 1}), frozenset({Lv // 2})):
                W = set(Ws)
                cnt = {}
                for v in starts:
                    d = sum(1 for i in range(Lv) if (v[i] == "C") != (i in W))
                    cnt[d] = cnt.get(d, 0) + 1
                prof = {d: F(c, h) for d, c in cnt.items()}
                for d in range(5):
                    ok(prof.get(d, F(0)) == profile(which, Ws, Lv).get(d, F(0)),
                       "brute profile L=%d d=%d" % (Lv, d))
                Wp = frozenset({0})
                tot = F(0)
                for v in starts:
                    for Y in itertools.product("ACGT", repeat=Lv):
                        pr = F(1)
                        for i in range(Lv):
                            pr *= F(19, 20) if Y[i] == v[i] else F(1, 60)
                        k1 = sum(1 for i in range(Lv) if Y[i] != ("C" if i in W else "A"))
                        k2 = sum(1 for i in range(Lv) if Y[i] != ("C" if i in Wp else "A"))
                        if k1 > K and k2 > K:
                            tot += pr * f_atom(k1) * f_atom(k2)
                ok(tot / h == joint_second(which, Ws, Wp, Lv, K),
                   "brute joint L=%d" % Lv)
    finally:
        L, K = Ls, Ks


def f_atom(k):
    return F((-1) ** k) * F(59) ** (K + 1 - k)


# ---------------------------------------------------------------- sweep
def ad_md_at(Lv, d):
    return ad_md(d, Lv, Lv // 25)


def cert_at(Lv):
    """Exact-variance Bernstein certificate at the pair, read length Lv.

    Returns (label, conditions) where conditions = (Delta>0, tau>=0,
    upper side, variance g, variance S) as booleans.
    """
    hS, cS = truth("S", Lv)
    hG, cG = truth("g", Lv)
    AM = [ad_md_at(Lv, d) for d in range(5)]
    AD = [p[0] for p in AM]
    MD = [p[1] for p in AM]
    V = AD[0] + AD[2] - 2 * AD[1]
    Wm = AD[1] + AD[3] - 2 * AD[2]
    if V >= -V and V >= Wm:
        W, lab = set(), "A"
    elif -V >= Wm:
        W, lab = {0}, "end"
    else:
        W, lab = {Lv // 2}, "mid"
    Ws = frozenset(W)
    pS = profile_at(hS, cS, Ws, Lv)
    pG = profile_at(hG, cG, Ws, Lv)
    phS = sum(pS.get(d, F(0)) * AD[d] for d in pS)
    phG = sum(pG.get(d, F(0)) * AD[d] for d in pG)
    vS = sum(pS.get(d, F(0)) * MD[d] for d in pS) - phS ** 2
    vG = sum(pG.get(d, F(0)) * MD[d] for d in pG) - phG ** 2
    delta = phG - phS
    t = delta / 2
    eta = F(59, 56) ** Lv / F(59) ** (Lv // 25 + 1)
    pg = pG.get(0, F(0)) / eta       # p_g in eta units
    n = 4 * (2 * Lv + 12) ** 4 * (2 * Lv + 15)
    c1 = delta > 0
    c2 = pg - phG + t >= 0
    c3 = 2 * pg - phS - t >= 1
    c4 = n * t * t >= F(21, 10) * (2 * vG + F(40, 59) * eta * t)
    c5 = n * t * t >= F(21, 10) * (2 * vS + F(40, 59) * eta * t)
    return lab, (c1, c2, c3, c4, c5)


def sweep():
    holds = []
    bad = []
    for Lv in range(4, 601):
        lab, cond = cert_at(Lv)
        if all(cond):
            holds.append(Lv)
        else:
            bad.append((Lv, lab, cond))
    ok(all(Lv in holds for Lv in range(4, 465)), "variance certificate on [4,464]")
    ok(465 not in holds, "variance certificate fails at 465")
    ok(all(Lv in holds for Lv in range(466, 601)), "variance certificate on [466,600]")
    ok([b[0] for b in bad] == [465], "465 is the only failure in [4,600]")
    # the failure at 465 is the Bernstein inequality alone
    ok(bad[0][2][:3] == (True, True, True), "box sides hold at 465")
    ok(not (bad[0][2][3] and bad[0][2][4]), "variance inequality fails at 465")


# ---------------------------------------------------------------- mutations
def mutations(W1, W2, W3, W4, AD, MD):
    def mphi(which, W, ADl=None):
        ADl = AD if ADl is None else ADl
        return sum(pp * ADl[d] for d, pp in profile(which, W).items())

    def mvar(which, W, MDl=None):
        MDl = MD if MDl is None else MDl
        p = profile(which, W)
        return sum(pp * MDl[d] for d, pp in p.items()) - mphi(which, W) ** 2

    # 1. K -> K+1 changes the per-read law: the a_0 pin fails
    a_bad, _ = ad_md(0, L, K + 1)
    ok(trunc(a_bad) != trunc(AD[0]), "mutation K+1 (a_0 pin)")

    # 2. n -> 2n: d_1 grows by sqrt 2, leaves [0.98, 0.99]
    d1_2n_lo = sqrt_br(F(2 * NL))[0] * (mphi("g", W1) - mphi("S", W1)) / sqrt_br(mvar("S", W1))[1]
    d1_2n_hi = sqrt_br(F(2 * NL))[1] * (mphi("g", W1) - mphi("S", W1)) / sqrt_br(mvar("S", W1))[0]
    ok(d1_2n_lo > F(99, 100) or d1_2n_hi < F(98, 100), "mutation n->2n (d_1 leaves [0.98,0.99])")

    # 3. Delta sign flip at w3: chain34 fails to reach 96/100
    x = (AD[0] - 2 * AD[1] + AD[2]) / 942
    VS3 = mvar("S", W3)
    d34_flip = sqrt_br(F(NL))[0] * x / sqrt_br(VS3)[1]
    q = F(112, 100)
    s3 = sqrt_br(mvar("g", W3) / VS3)[0]
    ok(not (Phi_br(q * s3 - d34_flip)[0] ** 2 >= F(96, 100)), "mutation Delta sign (chain34)")

    # 4. E -> 1/2: the q bracket fails
    ok(not (Phi_br(F(111, 100))[1] <= F(7, 8) - F(1, 2)), "mutation E=1/2 (q bracket)")

    # 5. s_g -> 1/2: chain34 fails
    d34_hi = sqrt_br(F(NL))[1] * (-x) / sqrt_br(VS3)[0]
    ok(not (Phi_br(q * F(1, 2) - d34_hi)[0] ** 2 >= F(96, 100)), "mutation s_g=1/2 (chain34)")

    # 6. Var_S(w3) + 1e-9 changes the pinned d_34 truncation
    d34_hi_mut = sqrt_br(F(NL))[1] * (-x) / sqrt_br(VS3 + F(1, 10 ** 9))[0]
    ok(trunc(d34_hi_mut) != trunc(d34_hi), "mutation Var_S3+1e-9 (d_34 pin)")

    # 7. eta exponent K instead of K+1: the eta pin fails
    eta_bad = F(59, 56) ** L / F(59) ** K
    ok(trunc(eta_bad, 25) != trunc(F("0.0000000000000000000000078"), 25),
       "mutation eta exponent K")

    # 8. rho_S sign: the Slepian hypothesis rho_S >= 0 is what the chain uses
    CS34 = joint_second("S", W3, W4) - mphi("S", W3) * mphi("S", W4)
    ok(not (-CS34 >= 0), "mutation rho_S sign caught by rho_S >= 0")

    # 9. L -> L-1 (statement-level): the profile pins fail
    ok(profile("S", W1, L - 1) != profile("S", W1), "mutation L-1 (profile pin)")


if __name__ == "__main__":
    main()
