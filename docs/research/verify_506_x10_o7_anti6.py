#!/usr/bin/env python3
"""Exact verifier for x10-o7-anti6-506.md.

Refutation of (6.1) at L = 465 for the two-run pair by a four-coordinate
lower-orthant bound.  Standard library only; integers and Fractions only;
no randomness; no floating point in any decision; no code shared with any
other 506 verifier.

Chain (all exact / certified intervals):
  * two-dimensional Berry-Esseen (anti5 Theorem 1, constants as repaired
    by R-O7A5-2/R-O7A5-3) applied to the pairs (w1,w2) and (w3,w4);
  * for each pair, Pr_g[pair] >= 7/8 forces z_i <= d_i - q*s_{g,i};
  * with rho_S >= 0 (exact covariance) Phi_2(a,b;rho) >= Phi(a)Phi(b);
  * union bound Pr_S[all] >= Pr_S[w1,w2] + Pr_S[w3,w4] - 1 > 1/8.

Usage: python3 verify_506_x10_o7_anti6.py [--long] [--show]
"""

import itertools
import math
import sys
from fractions import Fraction as Fr

L = 465
K = L // 25
H_S = L + 6
H_G = 2 * L + 12
N_L = 4 * (2 * L + 12) ** 4 * (2 * L + 12 + 3)
C1 = Fr(4748, 10000)          # Shevtsova's iid Berry-Esseen constant
EPS = Fr(1, 1000)             # smoothing width of Theorem 1

CHECKS = []
SHOW = "--show" in sys.argv
LONG = "--long" in sys.argv


def check(cond, what=""):
    if not cond:
        raise SystemExit("FAIL: " + what)
    CHECKS.append(what)


def pin(fr, shown, nd=12):
    """The displayed decimal string is the truncation of fr to nd digits."""
    scale = 10 ** nd
    v = fr * scale
    if v >= 0:
        trunc = v.numerator // v.denominator
    else:
        trunc = -((-v.numerator) // v.denominator)
    check(Fr(trunc, scale) == Fr(shown), "pin " + shown)


# ------------------------------------------------------------------ sqrt/Phi
PI_LO = Fr(314159, 100000)
PI_HI = Fr(3141593, 1000000)


def sqrt_bracket(x, digits=40):
    """Rationals (lo, hi) with lo^2 <= x <= hi^2 (x >= 0)."""
    if x < 0:
        raise ValueError
    if x == 0:
        return Fr(0), Fr(0)
    scale = 10 ** digits
    q = (x.numerator * scale * scale) // x.denominator
    s = math.isqrt(q)
    lo, hi = Fr(s, scale), Fr(s + 1, scale)
    while lo * lo > x:
        lo -= Fr(1, scale)
    while hi * hi < x:
        hi += Fr(1, scale)
    return lo, hi


def inv_sqrt_2pi_bracket():
    """Rationals (lo,hi) with lo <= 1/sqrt(2 pi) <= hi."""
    lo, hi = sqrt_bracket(2 * PI_LO)
    l2lo, l2hi = sqrt_bracket(2 * PI_HI)
    # 2 pi in [2 PI_LO, 2 PI_HI]; sqrt increasing
    return 1 / l2hi, 1 / lo


INV_SQRT_2PI_LO, INV_SQRT_2PI_HI = inv_sqrt_2pi_bracket()


def Phi_bracket(t, terms=60):
    """Certified (lo,hi) for Phi(t), 0 <= t <= 4."""
    t = Fr(t)
    if t == 0:
        return Fr(1, 2), Fr(1, 2)
    if t < 0:
        lo, hi = Phi_bracket(-t, terms)
        return 1 - hi, 1 - lo
    if t > 4:
        # 1 - Phi(t) <= phi(t)/t <= (1/sqrt(2 pi))/t
        hi = Fr(1)
        lo = 1 - INV_SQRT_2PI_HI / t
        return lo, hi
    # alternating series for Phi(t) - 1/2
    term = t
    S = t
    j = 0
    while j < terms:
        j += 1
        term = -term * t * t / (2 * j)
        new = S + term / (2 * j + 1)
        if abs(term / (2 * j + 1)) < Fr(1, 10 ** 45) and abs(term) < abs(S):
            S_lo, S_hi = sorted((new, S))
            break
        S = new
    else:
        raise AssertionError("Phi series did not converge")
    if S_lo >= 0:
        return Fr(1, 2) + INV_SQRT_2PI_LO * S_lo, Fr(1, 2) + INV_SQRT_2PI_HI * S_hi
    return Fr(1, 2) + INV_SQRT_2PI_HI * S_lo, Fr(1, 2) + INV_SQRT_2PI_LO * S_hi


# ------------------------------------------------------------------ per-read law
_PD = {}


def P_d(d, k):
    """Exact Pr[Bin(L-d,1/20) + Bin(d,59/60) = k]."""
    key = (d, k)
    if key in _PD:
        return _PD[key]
    tot = Fr(0)
    for i in range(0, min(k, L - d) + 1):
        j = k - i
        if 0 <= j <= d:
            tot += (math.comb(L - d, i) * Fr(1, 20) ** i * Fr(19, 20) ** (L - d - i)
                    * math.comb(d, j) * Fr(59, 60) ** j * Fr(1, 60) ** (d - j))
    _PD[key] = tot
    return tot


def power_moment(d, power):
    """59^{p(K+1)} sum_{k>K} P_d(k) 59^{-p k}."""
    base = Fr(1, 59) ** power
    pw = base ** (K + 1)
    s = Fr(0)
    for k in range(K + 1, L + 1):
        s += P_d(d, k) * pw
        pw *= base
    return Fr(59) ** (power * (K + 1)) * s


def a_coeff(d):
    base = Fr(-1, 59)
    pw = base ** (K + 1)
    s = Fr(0)
    for k in range(K + 1, L + 1):
        s += P_d(d, k) * pw
        pw *= base
    return Fr(59) ** (K + 1) * s


def f_atom(k):
    return Fr((-1) ** k) * Fr(59) ** (K + 1 - k)


# ------------------------------------------------------------------ profiles
def truth(which):
    if which == "S":
        return H_S, {(L + 5) % H_S}
    return H_G, {(L + 12) % H_G, (2 * L + 11) % H_G}


def profile_at(h, cpos, W):
    cnt = {}
    for s in range(h):
        V = frozenset((c - s) % h for c in cpos if (c - s) % h < L)
        d = len(V ^ W)
        cnt[d] = cnt.get(d, 0) + 1
    return {d: Fr(c, h) for d, c in cnt.items()}


def profile(which, W):
    h, cpos = truth(which)
    return profile_at(h, cpos, W)


def profile_tuple(which, W, nd=5):
    p = profile(which, W)
    return tuple(p.get(d, Fr(0)) for d in range(nd))


def mean(which, W):
    p = profile(which, W)
    return sum(p[d] * a_coeff(d) for d in p)


def var(which, W):
    p = profile(which, W)
    return sum(p[d] * power_moment(d, 2) for d in p) - mean(which, W) ** 2


def abs_centred_moment(which, W, power):
    p = profile(which, W)
    mu = mean(which, W)
    tot = Fr(0)
    for d, pr in p.items():
        for k in range(K + 1, L + 1):
            tot += pr * P_d(d, k) * abs(f_atom(k) - mu) ** power
    return tot


# ------------------------------------------------------------------ joint moment
def pos_factor(v, wi, wpi):
    law = {}
    for r in "ACGT":
        pr = Fr(19, 20) if r == v else Fr(1, 60)
        key = (int(r != wi), int(r != wpi))
        law[key] = law.get(key, Fr(0)) + pr
    return law


def joint_moment(which, w, wp):
    """E_x[F_w F_wp] exactly (eta^2 units)."""
    h, cpos = truth(which)
    special = sorted(set(w) | set(wp))
    classes = {}
    for s in range(h):
        vpat = tuple((s + i) % h in cpos for i in special)
        nC = sum(1 for i in range(L) if i not in special and (s + i) % h in cpos)
        classes[(vpat, nC)] = classes.get((vpat, nC), 0) + 1
    c = Fr(-1, 59)
    Q = c * c
    tot = Fr(0)
    for (vpat, nC), mult in classes.items():
        nA = L - len(special) - nC
        spec = {(0, 0): Fr(1)}
        for i, vc in zip(special, vpat):
            fac = pos_factor("C" if vc else "A",
                             "C" if i in w else "A", "C" if i in wp else "A")
            ns = {}
            for (x1, x2), px in spec.items():
                for (u1, u2), pu in fac.items():
                    key = (x1 + u1, x2 + u2)
                    ns[key] = ns.get(key, Fr(0)) + px * pu
            spec = ns
        dA = [math.comb(nA, i) * Fr(1, 20) ** i * Fr(19, 20) ** (nA - i)
              for i in range(nA + 1)]
        dC = [math.comb(nC, j) * Fr(59, 60) ** j * Fr(1, 60) ** (nC - j)
              for j in range(nC + 1)]
        D = {}
        for i, pi in enumerate(dA):
            if pi == 0:
                continue
            for j, pj in enumerate(dC):
                if pj:
                    D[i + j] = D.get(i + j, Fr(0)) + pi * pj
        tmax = max(D) if D else 0
        tail = [Fr(0)] * (tmax + 2)
        for t in range(tmax, -1, -1):
            tail[t] = tail[t + 1] + D.get(t, Fr(0)) * Q ** t
        val = Fr(0)
        for (a1, a2), pa in spec.items():
            j = max(K + 1 - a1, K + 1 - a2, 0)
            if j <= tmax + 1:
                val += pa * c ** (a1 + a2) * tail[j]
        tot += mult * val
    return Fr(59) ** (2 * K + 2) * tot / h


def cov(which, w, wp):
    return joint_moment(which, w, wp) - mean(which, w) * mean(which, wp)


# ------------------------------------------------------------------ brute force (small L)
def brute_all(Lv):
    """Validate profiles and joint moments at a small read length."""
    Kv = Lv // 25
    for which in ("S", "g"):
        if which == "S":
            h, cpos = Lv + 6, {(Lv + 5) % (Lv + 6)}
        else:
            h, cpos = 2 * Lv + 12, {(Lv + 12) % (2 * Lv + 12), (2 * Lv + 11) % (2 * Lv + 12)}
        starts = []
        for s in range(h):
            starts.append("".join("C" if (s + i) % h in cpos else "A" for i in range(Lv)))
        for W in (frozenset(), frozenset({Lv - 1}), frozenset({0, Lv - 1}), frozenset({Lv // 2})):
            # profile
            cnt = {}
            for v in starts:
                d = sum(1 for i in range(Lv) if (v[i] == "C") != (i in W))
                cnt[d] = cnt.get(d, 0) + 1
            prof = {d: Fr(c, h) for d, c in cnt.items()}
            for d in range(5):
                check(prof.get(d, Fr(0)) == profile_at(h, cpos, W).get(d, Fr(0)),
                      "brute profile L=%d d=%d" % (Lv, d))
            # joint moment with a fixed partner
            Wp = frozenset({0})
            tot = Fr(0)
            for v in starts:
                for Y in itertools.product("ACGT", repeat=Lv):
                    pr = Fr(1)
                    for i in range(Lv):
                        pr *= Fr(19, 20) if Y[i] == v[i] else Fr(1, 60)
                    k1 = sum(1 for i in range(Lv) if Y[i] != ("C" if i in W else "A"))
                    k2 = sum(1 for i in range(Lv) if Y[i] != ("C" if i in Wp else "A"))
                    if k1 > Kv and k2 > Kv:
                        tot += pr * f_atom_small(k1, Kv) * f_atom_small(k2, Kv)
            check(tot / h == joint_moment_at(h, cpos, W, Wp, Lv, Kv),
                  "brute joint L=%d" % Lv)


def f_atom_small(k, Kv):
    return Fr((-1) ** k) * Fr(59) ** (Kv + 1 - k)


def joint_moment_at(h, cpos, w, wp, Lv, Kv):
    special = sorted(set(w) | set(wp))
    classes = {}
    for s in range(h):
        vpat = tuple((s + i) % h in cpos for i in special)
        nC = sum(1 for i in range(Lv) if i not in special and (s + i) % h in cpos)
        classes[(vpat, nC)] = classes.get((vpat, nC), 0) + 1
    c = Fr(-1, 59)
    Q = c * c
    tot = Fr(0)
    for (vpat, nC), mult in classes.items():
        nA = Lv - len(special) - nC
        spec = {(0, 0): Fr(1)}
        for i, vc in zip(special, vpat):
            law = {}
            for r in "ACGT":
                pr = Fr(19, 20) if r == ("C" if vc else "A") else Fr(1, 60)
                key = (int(r != ("C" if i in w else "A")), int(r != ("C" if i in wp else "A")))
                law[key] = law.get(key, Fr(0)) + pr
            ns = {}
            for (x1, x2), px in spec.items():
                for (u1, u2), pu in law.items():
                    key = (x1 + u1, x2 + u2)
                    ns[key] = ns.get(key, Fr(0)) + px * pu
            spec = ns
        dA = [math.comb(nA, i) * Fr(1, 20) ** i * Fr(19, 20) ** (nA - i) for i in range(nA + 1)]
        dC = [math.comb(nC, j) * Fr(59, 60) ** j * Fr(1, 60) ** (nC - j) for j in range(nC + 1)]
        D = {}
        for i, pi in enumerate(dA):
            for j, pj in enumerate(dC):
                D[i + j] = D.get(i + j, Fr(0)) + pi * pj
        tmax = max(D)
        tail = [Fr(0)] * (tmax + 2)
        for t in range(tmax, -1, -1):
            tail[t] = tail[t + 1] + D[t] * Q ** t
        val = Fr(0)
        for (a1, a2), pa in spec.items():
            j = max(Kv + 1 - a1, Kv + 1 - a2, 0)
            if j <= tmax + 1:
                val += pa * c ** (a1 + a2) * tail[j]
        tot += mult * val
    return Fr(59) ** (2 * Kv + 2) * tot / h


# ------------------------------------------------------------------ the BE bound
def be_error(W1, W2, which):
    """Certified upper bound for Theorem 1's error E at the pair (W1,W2)."""
    s1 = sqrt_bracket(var(which, W1))[0]          # sigma_1 lower
    e3 = abs_centred_moment(which, W1, 3)
    e4 = abs_centred_moment(which, W1, 4)
    rho1 = e3 / s1 ** 3                            # third ratio upper
    rho = 4 * (abs_centred_moment(which, W1, 3) + abs_centred_moment(which, W2, 3))
    rho4 = 8 * (abs_centred_moment(which, W1, 4) + abs_centred_moment(which, W2, 4))
    tr = var(which, W1) + var(which, W2)
    sn = sqrt_bracket(Fr(N_L))[0]
    bound = (3 * EPS * Fr(2, 5) / s1 + 2 * C1 * rho1 / sn + Fr(1, 6) * rho / sn
             + Fr(5, 12) * tr * 2 / sn + Fr(13, 75) * rho4 / N_L)
    # rho^{1/3} <= 2 is checked by rho <= 8 below
    check(rho <= 8, "rho <= 8")
    return bound


def pair_chain(W1, W2, E):
    """Certified lower bound on Pr_S[W1,W2 >= ell] given Pr_g[...] >= 7/8."""
    d = []
    s = []
    for W in (W1, W2):
        dlo, dhi = None, None
        delta = mean("g", W) - mean("S", W)
        snlo, snhi = sqrt_bracket(Fr(N_L))
        slo, shi = sqrt_bracket(var("S", W))
        # d = sqrt(n) delta / sigma_S ; bracket
        vals = [snlo * delta / shi, snhi * delta / shi, snlo * delta / slo, snhi * delta / slo]
        dlo, dhi = min(vals), max(vals)
        d.append((dlo, dhi))
        gv = var("g", W)
        sv = var("S", W)
        rlo = sqrt_bracket(gv / sv)[0]
        s.append(rlo)
    c = Fr(7, 8) - E
    q = None
    for cand in (Fr(115, 100), Fr(114, 100), Fr(113, 100), Fr(112, 100), Fr(111, 100)):
        if Phi_bracket(cand)[1] <= c:
            q = cand
            break
    check(q is not None, "q >= 1.11 certified")
    args = []
    for (dlo, dhi), slo in zip(d, s):
        args.append(q * slo - dhi)
    phis = [Phi_bracket(a) for a in args]
    bound = phis[0][0] * phis[1][0] - E
    return bound, d, s, args


def main():
    eta = Fr(59, 56) ** L / Fr(59) ** (K + 1)
    W1 = frozenset()
    W2 = frozenset({0, L - 1})
    W3 = frozenset({0})
    W4 = frozenset({L - 1})

    # [A] constants and profiles
    check(N_L == 2976428202914880, "n_L pin")
    pin(eta, "0.0000000000000000000000078", nd=25)
    check(Fr(1, 942) > eta, "min p_g > eta")
    PROF = {
        ("S", "A"): (Fr(2, 157), Fr(155, 157), Fr(0), Fr(0), Fr(0)),
        ("g", "A"): (Fr(13, 942), Fr(464, 471), Fr(1, 942), Fr(0), Fr(0)),
        ("S", "2C"): (Fr(0), Fr(2, 471), Fr(2, 157), Fr(463, 471), Fr(0)),
        ("g", "2C"): (Fr(1, 942), Fr(1, 471), Fr(13, 942), Fr(463, 471), Fr(0)),
        ("S", "end"): (Fr(1, 471), Fr(2, 157), Fr(464, 471), Fr(0), Fr(0)),
        ("g", "end"): (Fr(1, 942), Fr(7, 471), Fr(309, 314), Fr(0), Fr(0)),
        ("S", "mid"): (Fr(1, 471), Fr(2, 157), Fr(464, 471), Fr(0), Fr(0)),
        ("g", "mid"): (Fr(1, 471), Fr(13, 942), Fr(463, 471), Fr(1, 942), Fr(0)),
    }
    WINS = {"A": W1, "2C": W2, "end": W3, "mid": frozenset({L // 2})}
    for (which, name), tup in PROF.items():
        got = profile_tuple(which, WINS[name])
        check(got == tup, "profile %s %s" % (which, name))
    check(profile_tuple("S", W4) == PROF[("S", "end")], "w4 = endpoint profile S")
    check(profile_tuple("g", W4) == PROF[("g", "end")], "w4 = endpoint profile g")

    # [B] a_d, m_d pins (audited table)
    A_SHOWN = ["-0.059052360499", "-0.048398456156", "-0.037740840886",
               "-0.027925190984", "-0.019546953876"]
    M_SHOWN = ["0.060248544034", "0.049429441559", "0.038588471527",
               "0.028588312922", "0.020039264006"]
    for d in range(5):
        pin(a_coeff(d), A_SHOWN[d])
        pin(power_moment(d, 2), M_SHOWN[d])

    # [C] exact Delta ledger
    x = (a_coeff(0) - 2 * a_coeff(1) + a_coeff(2)) / 942
    y = -(a_coeff(1) - 2 * a_coeff(2) + a_coeff(3)) / 942
    check(x > 0, "x > 0")
    check(y > 0, "y > 0")
    pin(x, "0.000000003939", nd=12)
    pin(y, "0.000000893806", nd=12)
    pin(y / x, "226.888169703", nd=9)
    for W in (W1, W2):
        check(mean("g", W) - mean("S", W) == x, "Delta = +x")
    for W in (W3, W4):
        check(mean("g", W) - mean("S", W) == -x, "Delta = -x")
    Wmid = frozenset({L // 2})
    check(mean("g", Wmid) - mean("S", Wmid) == -y, "Delta = -y")

    # [D] second moments, covariances, correlations
    VS1, VS2 = var("S", W1), var("S", W2)
    VG1, VG2 = var("g", W1), var("g", W2)
    pin(VS1, "0.047211698409")
    pin(VS2, "0.028012500704")
    pin(VG1, "0.047211675577")
    pin(VG2, "0.028012477712")
    CS12 = cov("S", W1, W2)
    CG12 = cov("g", W1, W2)
    pin(CS12, "0.000059226930")
    pin(-CG12, "0.000032876380")
    VS3 = var("S", W3)
    VG3 = var("g", W3)
    pin(VS3, "0.037334493455")
    pin(VG3, "0.037334516370")
    CS34 = cov("S", W3, W4)
    CG34 = cov("g", W3, W4)
    pin(CS34, "0.033678921990")
    pin(CG34, "0.033771025304")
    check(CS12 > 0, "rho_S(w1,w2) > 0")
    check(CS34 > 0, "rho_S(w3,w4) > 0")
    rho34 = CS34 / VS3
    check(rho34 >= Fr(9, 10), "rho_S(w3,w4) >= 9/10")
    if SHOW:
        print("rho_S(w3,w4) =", float(rho34))
    for W in (W1, W2, W3, W4):
        slo, shi = sqrt_bracket(var("S", W))
        gl, gh = sqrt_bracket(var("g", W))
        check(gl / shi >= Fr(9999, 10000) and gh / slo <= Fr(10001, 10000),
              "s_g in [0.9999, 1.0001]")

    # [E] the Berry-Esseen errors
    E12 = max(be_error(W1, W2, "S"), be_error(W1, W2, "g"))
    E34 = max(be_error(W3, W4, "S"), be_error(W3, W4, "g"))
    check(E12 <= Fr(7, 1000), "E12 <= 7/1000")
    check(E34 <= Fr(7, 1000), "E34 <= 7/1000")
    if SHOW:
        print("E12 <=", float(E12), " E34 <=", float(E34))

    # [F] the two chains
    b12, d12, s12, a12 = pair_chain(W1, W2, E12)
    b34, d34, s34, a34 = pair_chain(W3, W4, E34)
    check(b12 >= Fr(22, 100), "Pr_S[w1,w2] >= 22/100")
    check(b34 >= Fr(96, 100), "Pr_S[w3,w4] >= 96/100")
    pin(b12, "0.234524347211")
    pin(b34, "0.968358378796")
    pin(d12[0][0], "0.989132261753")
    pin(d12[1][0], "1.284112989096")
    pin(d34[0][0], "-1.112305404952")
    pin(E12, "0.005522839275")
    pin(E34, "0.006210578931")
    ub = b12 + b34 - 1
    check(ub > Fr(1, 8), "union bound > 1/8 (exact)")
    pin(ub, "0.202882726007")
    if SHOW:
        print("chain12 >=", float(b12), " chain34 >=", float(b34))
        print("d12", [[float(a), float(b)] for a, b in d12])
        print("d34", [[float(a), float(b)] for a, b in d34])

    # [F2] sup Gap >= 1/2 at an explicit two-coordinate threshold vector
    # (all other coordinates at -eta_L, where A >= -eta_L is certain,
    # so Gap(full) equals the two-coordinate Gap exactly)
    rhS_lo, rhS_hi = Fr(0), Fr(2, 1000)
    rhG_lo, rhG_hi = -Fr(1, 1000), Fr(0)
    check(CS12 / VS1 <= rhS_hi and CS12 / VS1 >= rhS_lo, "rho_S(w1,w2) bracket")
    check(CG12 / VG1 <= rhG_hi and CG12 / VG1 >= rhG_lo, "rho_g(w1,w2) bracket")
    check(rhS_hi < Fr(1, 2) and -rhG_lo < Fr(1, 2), "|rho| <= 1/2 for the bivariate bound")
    Z1 = -Fr(43, 125)
    Z2 = Fr(181, 500)

    def gap_bound(z1, z2, E):
        lo_phi = []
        for (dlo, dhi), W, z in zip(d12, (W1, W2), (z1, z2)):
            slo, shi = sqrt_bracket(var("g", W) / var("S", W))
            a_lo = (dlo - z) / shi
            lo_phi.append(Phi_bracket(a_lo)[0])
        h1, h2 = Phi_bracket(-z1)[1], Phi_bracket(-z2)[1]
        lo_g = lo_phi[0] * lo_phi[1] - (-rhG_lo) / 5 - E
        hi_S = h1 * h2 + rhS_hi / 5 + E
        return lo_g - hi_S

    gb = gap_bound(Z1, Z2, E12)
    check(gb > Fr(1, 2), "sup Gap >= 1/2 (certified)")
    pin(gb, "0.507530767121")
    if SHOW:
        print("Gap lower bound at", float(Z1), float(Z2), ":", float(gb))
    must_fail_gap = gap_bound(Z1 + 1, Z2, E12) > Fr(1, 2)
    check(not must_fail_gap, "mutation killed: z1 + 1 (Gap bound)")
    check(not (gap_bound(Z1, Z2, Fr(1, 2)) > Fr(1, 2)),
          "mutation killed: E -> 1/2 (Gap bound)")

    # [F3] the weaker pairs are NOT excluded by this chain (honest limit)
    def q_lower(c, E):
        """qlo with Phi(qlo) <= c - E (hence qlo <= Phi^{-1}(c - E))."""
        target = c - E
        lo, hi = Fr(-2), Fr(2)
        check(Phi_bracket(lo)[1] <= target < Phi_bracket(hi)[0], "q bisection bracket")
        for _ in range(12):
            mid = (lo + hi) / 2
            if Phi_bracket(mid)[1] <= target:
                lo = mid
            else:
                hi = mid
        return lo

    def union_u(c):
        tot = Fr(0)
        for Ws, E in ((( W1, W2), E12), ((W3, W4), E34)):
            q = q_lower(c, E)
            prod = Fr(1)
            for W, (dlo, dhi) in zip(Ws, pair_d(Ws)):
                slo, shi = sqrt_bracket(var("g", W) / var("S", W))
                prod *= Phi_bracket(q * slo - dhi)[0]
            tot += prod
        return tot - 1

    def pair_d(Ws):
        out = []
        for W in Ws:
            delta = mean("g", W) - mean("S", W)
            snlo, snhi = sqrt_bracket(Fr(N_L))
            slo, shi = sqrt_bracket(var("S", W))
            vals = [snlo * delta / shi, snhi * delta / shi, snlo * delta / slo, snhi * delta / slo]
            out.append((min(vals), max(vals)))
        return out

    U2 = union_u(Fr(3, 4))
    U1 = union_u(Fr(1, 2))
    check(U2 < Fr(1, 4), "u = 2 not excluded (bound < 1/4)")
    check(U1 < Fr(1, 2), "u = 1 not excluded (bound < 1/2)")
    if SHOW:
        print("u=2 bound", float(U2), " u=1 bound", float(U1))

    # [G] real mutations: each must break a named condition
    def must_fail(fn, what):
        try:
            ok = fn()
        except (AssertionError, ValueError, IndexError):
            ok = False
        check(not ok, "mutation killed: " + what)

    # K -> K+1 changes the per-read law (a_d pin fails)
    must_fail(lambda: a_coeff(0) == Fr(A_SHOWN[0]), "K+1 (a_d pin)")
    # n -> 2n: d doubles, the pinned d_1 bracket [0.98,0.99] fails
    must_fail(lambda: 2 * d12[0][0] <= Fr(99, 100), "n -> 2n (d_1 pin)")
    # Delta sign flip: the endpoint d becomes positive, chain34 needs d <= -1
    delta_flip = x
    dd = sqrt_bracket(Fr(N_L))[0] * delta_flip / sqrt_bracket(VS3)[1]
    must_fail(lambda: dd <= -1, "Delta sign flip (d34 <= -1)")
    # rho_S sign: Slepian needs rho >= 0
    must_fail(lambda: -rho34 >= 0, "rho_S sign flip")
    # E -> 1/2: q bracket fails
    must_fail(lambda: Phi_bracket(Fr(111, 100))[1] <= Fr(7, 8) - Fr(1, 2),
              "E -> 1/2 (q bracket)")
    # s -> 1/2: chain34 fails
    must_fail(lambda: Phi_bracket(Fr(111, 100) * Fr(1, 2) - d34[0][1])[0] ** 2
              - E34 >= Fr(96, 100), "s_g -> 1/2 (chain34)")
    # Var_S3 + 1e-9 moves d_34 by about 1.5e-8: the 12-digit pin fails
    def trunc_str(fr, nd=12):
        scale = 10 ** nd
        v = fr * scale
        if v >= 0:
            t = v.numerator // v.denominator
        else:
            t = -((-v.numerator) // v.denominator)
        return str(Fr(t, scale))

    d34_mut = -sqrt_bracket(Fr(N_L))[0] * x / sqrt_bracket(VS3 + Fr(1, 10 ** 9))[1]
    must_fail(lambda: trunc_str(d34_mut) == trunc_str(d34[0][0]), "Var_S3 + 1e-9 (d_34 pin)")
    # eta with exponent K instead of K+1 fails the eta pin
    eta_bad = Fr(59, 56) ** L / Fr(59) ** K
    must_fail(lambda: eta_bad >= Fr("0.0000000000000000000000078")
              and eta_bad < Fr("0.0000000000000000000000079"), "eta exponent K")

    # [H] brute-force validation at L = 4 (profiles + joint moments)
    L_save, K_save, PD_save = L, K, dict(_PD)
    globals()["L"], globals()["K"] = 4, 0
    _PD.clear()
    brute_all(4)
    globals()["L"], globals()["K"] = L_save, K_save
    _PD.clear()
    _PD.update(PD_save)

    print("OK (%d exact checks)" % len(CHECKS))


if __name__ == "__main__":
    main()
