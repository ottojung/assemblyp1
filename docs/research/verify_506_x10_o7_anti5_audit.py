#!/usr/bin/env python3
"""Independent audit verifier for the O7 anti4 and anti5 notes (#506, milestone 2).

Audits docs/research/x10-o7-anti4-506.md and docs/research/x10-o7-anti5-506.md
from scratch: the window ledger, the moment tables, Lemmas 2.1-2.2, the
two-dimensional Berry-Esseen bound and its constants, and the certified
orthant chain at L = 465.  Written for the audit; no code shared with either
packet verifier or with any other 506 verifier.

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision.

Blocks
  [A] L = 465 window profiles of the two-run pair straight from the circular
      C-position sets, every window type, pinned; min positive p_g; p_g >
      eta_L; the count of windows with Delta > 0.
  [B] exact per-read moments a_d, m_d, m3_d, m4_d from the binomial double
      sum; small-L brute force over all 4^L reads; pinned truncations.
  [C] exact joint second moments by an independent class decomposition with
      an exact 2-D kernel at the special positions; validated by brute force
      at L = 4, 5 for K = 0, 1, 2; the diagonal identity against
      sum_d p(d) m_d; variances, covariances and correlation brackets.
  [D] d_1, d_2 and sd ratio brackets (coarse and fine); the two-coordinate
      Bernstein caps.
  [E] the 2-D Berry-Esseen error: every constant, the boundary term for each
      truth with its own sigma_1, E <= 71/10000.
  [F] the certified orthant chain at L = 465 for u = 3, 4 (excluded) and
      u = 2, 1 (not excluded), with exact Phi brackets.
  [G] statement-level mutations: each mutated input is fed back into a named
      check, which must then fail.
"""

import time
from fractions import Fraction as Fr
from math import comb, factorial, isqrt
from itertools import product

T0 = time.time()
CHECKS = 0


def check(cond, what=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + what)
    return True


def mark(msg):
    print("[%6.1fs] %s" % (time.time() - T0, msg))


# ---------------------------------------------------------------- decimals
def trunc(fr, nd=12):
    """Exact truncation toward zero to nd decimals."""
    num, den = fr.numerator, fr.denominator
    sign = "-" if num < 0 else ""
    num = abs(num)
    scale = 10 ** nd
    q = (num * scale) // den
    return sign + str(q // scale) + "." + str(q % scale).zfill(nd)


def trunc_sci(fr, sig=12):
    """Exact significant-digit truncation toward zero, e.g. 3.93941263693e-9."""
    if fr == 0:
        return "0"
    num, den = abs(fr.numerator), fr.denominator
    sign = "-" if fr < 0 else ""

    def ge(e):
        if e >= 0:
            return num >= den * 10 ** e
        return num * 10 ** (-e) >= den

    e = len(str(num)) - len(str(den))
    while not ge(e):
        e -= 1
    while ge(e + 1):
        e += 1
    shift = sig - 1 - e
    if shift >= 0:
        mant = (num * 10 ** shift) // den
    else:
        mant = num // (den * 10 ** (-shift))
    return sign + str(mant)[0] + "." + str(mant)[1:] + "e" + str(e)


def pin(fr, shown, nd=12):
    check(trunc(fr, nd) == shown, "pin %s != %s" % (shown, trunc(fr, nd)))


def pin_sci(fr, shown):
    check(trunc_sci(fr) == shown, "pin %s != %s" % (shown, trunc_sci(fr)))


# ---------------------------------------------------------------- sqrt / pi
def sqrt_bracket(r):
    """r >= 0 -> (lo, hi) with lo <= sqrt(r) <= hi, exact."""
    p, q = r.numerator, r.denominator
    s = isqrt(p * q)
    return Fr(s, q), Fr(s + 1, q)


# pi in [PI_LO, PI_HI]: 3.1415926535897932384626433832795 <= pi
PI_LO = Fr(31415926535897932384626433832795, 10 ** 31)
PI_HI = PI_LO + Fr(1, 10 ** 31)
S2P_LO, S2P_HI = sqrt_bracket(2 * PI_LO)
INV_LO, INV_HI = 1 / S2P_HI, 1 / S2P_LO


def _round_out(x, scale):
    """(lo, hi) rationals with denominator scale and lo <= x <= hi."""
    num = (x.numerator * scale) // x.denominator
    return Fr(num, scale), Fr(num + 1, scale)


def _series(x, J):
    """Partial alternating Taylor sum of erf and the first omitted term."""
    term = x
    s = Fr(0)
    for j in range(J + 1):
        s += term
        term = -term * x * x * (2 * j + 1) / (2 * (j + 1) * (2 * j + 3))
    return s, abs(term)


def _series_bracket(x, J):
    s, rem = _series(x, J)
    return Fr(1, 2) + INV_LO * (s - rem), Fr(1, 2) + INV_HI * (s + rem)


def _tail_bracket(x):
    """Phi(x) bracket for x > 0 via Mills ratio; exact."""
    y = x * x / 2
    T = Fr(0)
    term = Fr(1)
    for j in range(61):
        T += term
        term = term * y / (j + 1)
    ehi = T + 2 * y ** 61 / factorial(61)
    plo, phi_hi = 1 / (ehi * S2P_HI), 1 / (T * S2P_LO)
    qlo = plo * (Fr(1) / x - Fr(1) / x ** 3)
    qhi = phi_hi * (Fr(1) / x - Fr(1) / x ** 3 + Fr(3) / x ** 5)
    return 1 - qhi, 1 - qlo


def Phi_bracket(x, J=80, PREC=40):
    """Rigorous (lo, hi) for the standard normal CDF at a rational x."""
    if x < 0:
        lo, hi = Phi_bracket(-x, J, PREC)
        return 1 - hi, 1 - lo
    xl, xh = _round_out(x, 10 ** PREC)
    if xh <= 2:
        return _series_bracket(xl, J)[0], _series_bracket(xh, J)[1]
    if xl >= 2:
        return _tail_bracket(xl)[0], _tail_bracket(xh)[1]
    return _series_bracket(xl, J)[0], _tail_bracket(xh)[1]


# ---------------------------------------------------------------- per-read law
L = 465
K = L // 25


_PD_CACHE = {}


def P_d(d, k, Lv=L):
    """Exact Pr[Bin(L-d,1/20) + Bin(d,59/60) = k] (memoised)."""
    key = (d, k, Lv)
    cached = _PD_CACHE.get(key)
    if cached is not None:
        return cached
    tot = Fr(0)
    for i in range(0, min(k, Lv - d) + 1):
        j = k - i
        if 0 <= j <= d:
            tot += (comb(Lv - d, i) * Fr(1, 20) ** i * Fr(19, 20) ** (Lv - d - i)
                    * comb(d, j) * Fr(59, 60) ** j * Fr(1, 60) ** (d - j))
    _PD_CACHE[key] = tot
    return tot


def moment(d, power, Lv=L, Kv=K):
    base = Fr(1, 59) ** power
    pw = base ** (Kv + 1)
    s = Fr(0)
    for k in range(Kv + 1, Lv + 1):
        s += P_d(d, k, Lv) * pw
        pw *= base
    return Fr(59) ** (power * (Kv + 1)) * s


def a_moment(d, Lv=L, Kv=K):
    base = Fr(-1, 59)
    pw = base ** (Kv + 1)
    s = Fr(0)
    for k in range(Kv + 1, Lv + 1):
        s += P_d(d, k, Lv) * pw
        pw *= base
    return Fr(59) ** (Kv + 1) * s


# ---------------------------------------------------------------- profiles
def pair_windows(which, Lv):
    """(h, C-position set) of the two-run truth at read length Lv."""
    if which == "S":
        h = Lv + 6
        return h, {(Lv + 5) % h}
    h = 2 * Lv + 12
    return h, {(Lv + 12) % h, (2 * Lv + 11) % h}


def profile_at(h, cpos, W, Lv):
    cnt = {}
    for s in range(h):
        V = frozenset((c - s) % h for c in cpos if (c - s) % h < Lv)
        d = len(V ^ W)
        cnt[d] = cnt.get(d, 0) + 1
    return {d: Fr(c, h) for d, c in cnt.items()}


def profile(which, W, Lv=L):
    h, cpos = pair_windows(which, Lv)
    return profile_at(h, cpos, W, Lv)


def profile_tuple(which, W, Lv=L, nd=5):
    p = profile(which, W, Lv)
    return tuple(p.get(d, Fr(0)) for d in range(nd))


# ---------------------------------------------------------------- joint moment
def pos_factor(v, wi, wpi):
    """Law of (u, u') = (1[r != wi], 1[r != wpi]) for one read letter r ~ K(v,.)."""
    law = {}
    for r in "ACGT":
        pr = Fr(19, 20) if r == v else Fr(1, 60)
        key = (r != wi, r != wpi)
        law[key] = law.get(key, Fr(0)) + pr
    return law


def joint_moment_circ(h, cpos, w, wp, Lv, Kv):
    """E_x[F_w F_wp] exactly (eta^2 units) for a circular truth (h, cpos).

    Per start window the read positions are independent.  Outside the special
    positions (those in w or wp) the same mismatch hits both coordinates, so
    the count t there is Bin(n_A,1/20)+Bin(n_C,59/60); at the special
    positions an exact kernel over (a1,a2) is convolved.  With
    f(k) = (-1)^k 59^{K+1-k} on k > K and c = -1/59:
        E[f(t+a1) f(t+a2)] = c^{a1+a2} sum_{t >= j} D_t (c^2)^t,
    j = max(K+1-a1, K+1-a2, 0).
    """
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
            fac = pos_factor("C" if vc else "A",
                             "C" if i in w else "A", "C" if i in wp else "A")
            ns = {}
            for (x1, x2), px in spec.items():
                for (u1, u2), pu in fac.items():
                    key = (x1 + u1, x2 + u2)
                    ns[key] = ns.get(key, Fr(0)) + px * pu
            spec = ns
        dA = [comb(nA, i) * Fr(1, 20) ** i * Fr(19, 20) ** (nA - i) for i in range(nA + 1)]
        dC = [comb(nC, j) * Fr(59, 60) ** j * Fr(1, 60) ** (nC - j) for j in range(nC + 1)]
        D = {}
        for i, pi in enumerate(dA):
            if pi == 0:
                continue
            for j, pj in enumerate(dC):
                if pj == 0:
                    continue
                D[i + j] = D.get(i + j, Fr(0)) + pi * pj
        tmax = max(D) if D else 0
        tail = [Fr(0)] * (tmax + 2)
        for t in range(tmax, -1, -1):
            tail[t] = tail[t + 1] + D.get(t, Fr(0)) * Q ** t
        val = Fr(0)
        for (a1, a2), pa in spec.items():
            j = max(Kv + 1 - a1, Kv + 1 - a2, 0)
            if j <= tmax + 1:
                val += pa * c ** (a1 + a2) * tail[j]
        tot += mult * val
    return Fr(59) ** (2 * Kv + 2) * tot / h


def joint_moment(which, w, wp, Lv=L, Kv=K):
    h, cpos = pair_windows(which, Lv)
    return joint_moment_circ(h, cpos, w, wp, Lv, Kv)


def brute_joint_circ(h, cpos, w, wp, Lv, Kv):
    """Direct sum over the h start windows and all 4^Lv reads (small Lv)."""
    tot = Fr(0)
    for s in range(h):
        v = ["C" if (s + i) % h in cpos else "A" for i in range(Lv)]
        for Y in product("ACGT", repeat=Lv):
            pr = Fr(1)
            for i in range(Lv):
                pr *= Fr(19, 20) if Y[i] == v[i] else Fr(1, 60)
            k1 = sum(1 for i in range(Lv) if Y[i] != ("C" if i in w else "A"))
            k2 = sum(1 for i in range(Lv) if Y[i] != ("C" if i in wp else "A"))
            if k1 > Kv and k2 > Kv:
                f1 = Fr((-1) ** k1) * Fr(59) ** (Kv + 1 - k1)
                f2 = Fr((-1) ** k2) * Fr(59) ** (Kv + 1 - k2)
                tot += pr * f1 * f2
    return tot / h


# ---------------------------------------------------------------- main
def main():
    mark("start")
    eta = Fr(59, 56) ** L / Fr(59) ** (K + 1)
    n_L = 4 * (2 * L + 12) ** 4 * (2 * L + 12 + 3)

    # ============================================================ [A]
    mark("[A] window profiles")
    names = {"A": frozenset(), "2C": frozenset({0, L - 1}),
             "end0": frozenset({0}), "endL": frozenset({L - 1}),
             "mid1": frozenset({1}), "mid2": frozenset({2}),
             "midmid": frozenset({L // 2})}
    PINS = {
        "A": (("2/157", "155/157", "0", "0", "0"),
              ("13/942", "464/471", "1/942", "0", "0")),
        "2C": (("0", "2/471", "2/157", "463/471", "0"),
               ("1/942", "1/471", "13/942", "463/471", "0")),
        "end0": (("1/471", "2/157", "464/471", "0", "0"),
                 ("1/942", "7/471", "309/314", "0", "0")),
        "endL": (("1/471", "2/157", "464/471", "0", "0"),
                 ("1/942", "7/471", "309/314", "0", "0")),
        "mid1": (("1/471", "2/157", "464/471", "0", "0"),
                 ("1/471", "13/942", "463/471", "1/942", "0")),
        "mid2": (("1/471", "2/157", "464/471", "0", "0"),
                 ("1/471", "13/942", "463/471", "1/942", "0")),
        "midmid": (("1/471", "2/157", "464/471", "0", "0"),
                   ("1/471", "13/942", "463/471", "1/942", "0")),
    }
    PROF = {}
    for nm, W in names.items():
        ps, pg = profile_tuple("S", W), profile_tuple("g", W)
        PROF[nm] = (ps, pg)
        for got, want in zip(ps, PINS[nm][0]):
            check(str(got) == want, "[A] p_S pin %s %s" % (nm, want))
        for got, want in zip(pg, PINS[nm][1]):
            check(str(got) == want, "[A] p_g pin %s %s" % (nm, want))
        check(sum(ps) == 1 and sum(pg) == 1, "[A] profiles sum to 1 " + nm)
    check(sum(profile("S", frozenset()).values()) == 1, "[A] |S| normalisation")
    check(sum(profile("g", frozenset()).values()) == 1, "[A] |g| normalisation")
    minpg = min(v for nm in names for v in PROF[nm][1] if v > 0)
    check(minpg == Fr(1, 942), "[A] min positive p_g = 1/942")
    check(Fr(1, 942) > eta, "[A] min p_g > eta_L")
    pin_sci(eta, "7.80844641839e-24")

    # ============================================================ [B]
    mark("[B] per-read moments")
    A = [a_moment(d) for d in range(5)]
    M2 = [moment(d, 2) for d in range(5)]
    M3 = [moment(d, 3) for d in range(5)]
    M4 = [moment(d, 4) for d in range(5)]
    for d in range(5):
        check(sum(P_d(d, k) for k in range(L + 1)) == 1, "[B] P_d is a law %d" % d)
    A_PIN = ["-0.059052360499", "-0.048398456156", "-0.037740840886",
             "-0.027925190984", "-0.019546953876"]
    M_PIN = ["0.060248544034", "0.049429441559", "0.038588471527",
             "0.028588312922", "0.020039264006"]
    for d in range(5):
        pin(A[d], A_PIN[d])
        pin(M2[d], M_PIN[d])
    # small-L brute force over all 4^4 reads (K = 0) for a_d, m_d, m3_d
    Lb, Kb = 4, 0
    for w in (frozenset(), frozenset({0, 2})):
        for vc in (frozenset(), frozenset({1})):
            ba = bm = bm3 = Fr(0)
            for Y in product("ACGT", repeat=Lb):
                pr = Fr(1)
                for i in range(Lb):
                    vi = "C" if i in vc else "A"
                    pr *= Fr(19, 20) if Y[i] == vi else Fr(1, 60)
                k = sum(1 for i in range(Lb) if Y[i] != ("C" if i in w else "A"))
                if k > Kb:
                    ba += pr * Fr(-1, 59) ** k
                    bm += pr * Fr(1, 59) ** (2 * k)
                    bm3 += pr * Fr(1, 59) ** (3 * k)
            dd = len(vc ^ w)
            check(59 * ba == a_moment(dd, Lb, Kb), "[B] a_d brute force L=4")
            check(59 ** 2 * bm == moment(dd, 2, Lb, Kb), "[B] m_d brute force L=4")
            check(59 ** 3 * bm3 == moment(dd, 3, Lb, Kb), "[B] m3_d brute force L=4")

    # ============================================================ [C]
    mark("[C] joint second moments")
    for Lv in (4, 5):
        for Kv in (0, 1, 2):
            for vc, w, wp in [({0}, {0}, {1}), (set(), {1}, {0, 2}),
                             ({0, 2}, {1}, {0, 1, 2}), ({1}, {0, 1}, {1})]:
                b = brute_joint_circ(Lv, vc, w, wp, Lv, Kv)
                h = Lv
                d = joint_moment_circ(h, vc, w, wp, Lv, Kv)
                check(b == d, "[C] brute force joint L=%d K=%d" % (Lv, Kv))
    for which in ("S", "g"):
        for W in (frozenset(), frozenset({0, L - 1}), frozenset({1})):
            p = profile(which, W)
            check(joint_moment(which, W, W) == sum(p[d] * M2[d] for d in p if d < 5),
                  "[C] diagonal identity")
    W1, W2 = frozenset(), frozenset({0, L - 1})
    data = {}
    for which in ("S", "g"):
        p1, p2 = profile(which, W1), profile(which, W2)
        mu1 = sum(p1[d] * A[d] for d in p1)
        mu2 = sum(p2[d] * A[d] for d in p2)
        v1 = sum(p1[d] * M2[d] for d in p1) - mu1 ** 2
        v2 = sum(p2[d] * M2[d] for d in p2) - mu2 ** 2
        cov = joint_moment(which, W1, W2) - mu1 * mu2
        data[which] = dict(mu=(mu1, mu2), var=(v1, v2), cov=cov)
    VAR_PIN = {("g", 0): "0.047211675577", ("S", 0): "0.047211698409",
               ("g", 1): "0.028012477712", ("S", 1): "0.028012500704"}
    for (which, i), shown in VAR_PIN.items():
        pin(data[which]["var"][i], shown)
    pin(data["g"]["cov"], "-0.000032876380")
    pin(data["S"]["cov"], "0.000059226930")
    rho = {}
    for which in ("S", "g"):
        v1, v2 = data[which]["var"]
        s = sqrt_bracket(v1 * v2)
        rho[which] = (data[which]["cov"] / s[1], data[which]["cov"] / s[0])
    check(rho["g"][0] >= Fr(-1, 1000) and rho["g"][1] < 0,
          "[C] -1/1000 <= rho_g < 0")
    check(rho["S"][0] > 0 and rho["S"][1] <= Fr(2, 1000),
          "[C] 0 < rho_S <= 2/1000")

    # ============================================================ [D]
    mark("[D] distance brackets and Bernstein caps")
    Delta = (A[0] - 2 * A[1] + A[2]) / 942
    check(Delta > 0, "[D] Delta > 0")
    x = Delta  # Delta is already in eta_L units
    pin_sci(x, "3.93941263693e-9")
    # every one of the L+2 tested windows: Delta(C A^{L-1}) = -x, middles -y
    Y = -(A[1] - 2 * A[2] + A[3]) / 942
    pin_sci(Y, "8.93806122899e-7")
    pin_sci(Y / x, "2.26888169703e2")
    check(Y > 0, "[D] y > 0")
    positive = 0
    for a in range(L):
        W = frozenset({a})
        ps, pg = profile("S", W), profile("g", W)
        dl = sum((pg.get(dd, Fr(0)) - ps.get(dd, Fr(0))) * A[dd] for dd in range(5))
        if dl > 0:
            positive += 1
        check(dl == (-x if a in (0, L - 1) else -Y), "[D] single-C Delta at %d" % a)
    check(profile("S", W1) and profile("g", W1), "[D] nonempty")
    check(sum((profile("g", W1).get(dd, Fr(0)) - profile("S", W1).get(dd, Fr(0))) * A[dd]
              for dd in range(5)) == x, "[D] Delta(A^L) = x")
    check(sum((profile("g", W2).get(dd, Fr(0)) - profile("S", W2).get(dd, Fr(0))) * A[dd]
              for dd in range(5)) == x, "[D] Delta(2C) = x")
    positive += 2
    check(positive == 2, "[D] exactly two of the L+2 windows have Delta > 0")
    sn = sqrt_bracket(Fr(n_L))
    d = []
    for i in (0, 1):
        lo = sn[0] * Delta / sqrt_bracket(data["S"]["var"][i])[1]
        hi = sn[1] * Delta / sqrt_bracket(data["S"]["var"][i])[0]
        d.append((lo, hi))
    check(d[0][0] > Fr(98, 100) and d[0][1] < Fr(99, 100), "[D] d_1 in [0.98,0.99]")
    check(d[1][0] > Fr(128, 100) and d[1][1] < Fr(129, 100),
          "[D] d_2 in [1.28,1.29]")
    for i in (0, 1):
        r = sqrt_bracket(data["g"]["var"][i] / data["S"]["var"][i])
        check(r[0] > Fr(9999, 10000) and r[1] < Fr(10001, 10000),
              "[D] sd_g/sd_S in [0.9999,1.0001]")
    check(d[0][0] > Fr(9891322560, 10 ** 10) and d[0][1] < Fr(9891322742, 10 ** 10),
          "[D] d_1 fine bracket (upper endpoint rounded up)")
    check(d[0][1] > Fr(9891322741, 10 ** 10),
          "[D] the displayed d_1 upper 0.9891322741 is a truncated rigorous 0.98913227414")
    check(d[1][0] > Fr(12841129816, 10 ** 10) and d[1][1] < Fr(12841130052, 10 ** 10),
          "[D] d_2 fine bracket")

    def cap(which, t1, t2):
        v1, v2 = data[which]["var"]
        c = data[which]["cov"]
        det = v1 * v2 - c * c
        q = (v2 * t1 * t1 - 2 * c * t1 * t2 + v1 * t2 * t2) / det
        return Fr(n_L, 2) * q

    CAP_PIN = {("g", "xx"): "1.314814650978", ("S", "xx"): "1.311599280977",
               ("g", "hh"): "0.328703662744", ("S", "hh"): "0.327899820244",
               ("g", "x0"): "0.489191951996", ("S", "x0"): "0.489192613148"}
    for (which, tt), shown in CAP_PIN.items():
        t1, t2 = {"xx": (x, x), "hh": (x / 2, x / 2), "x0": (x, 0)}[tt]
        pin(cap(which, t1, t2), shown)
    check(cap("g", x, x) < Fr(21, 10), "[D] Q_g(x) < 21/10")
    check(cap("S", x, x) < Fr(21, 10), "[D] Q_S(x) < 21/10")
    check(cap("g", x / 2, x / 2) < Fr(21, 10), "[D] Q_g(x/2) < 21/10")
    for i in range(0, 11):
        tg = (x * i / 10, x * i / 10)
        ts = (x - tg[0], x - tg[1])
        check(min(cap("g", *tg), cap("S", *ts)) <= cap("g", x, x),
              "[D] split cap %d" % i)

    # ============================================================ [E]
    mark("[E] two-dimensional Berry-Esseen error")
    per = {}
    for which in ("S", "g"):
        p1, p2 = profile(which, W1), profile(which, W2)
        per[which] = dict(
            e3_1=sum(p1[dd] * M3[dd] for dd in p1), e3_2=sum(p2[dd] * M3[dd] for dd in p2),
            e4_1=sum(p1[dd] * M4[dd] for dd in p1), e4_2=sum(p2[dd] * M4[dd] for dd in p2))
    EPS = Fr(1, 1000)
    SUP_PHI = Fr(2, 5)
    C1 = Fr(4748, 10000)
    rho1 = max(16 * per[t][e3] / sqrt_bracket(data[t]["var"][i])[0] ** 3
               for t in ("S", "g") for i, e3 in ((0, "e3_1"), (1, "e3_2")))
    rho_U = max(8 * (per[t]["e3_1"] + per[t]["e3_2"]) for t in ("S", "g"))
    rho4_U = max(16 * (per[t]["e4_1"] + per[t]["e4_2"]) for t in ("S", "g"))
    trmax = max(data[t]["var"][0] + data[t]["var"][1] for t in ("S", "g"))
    # cube-root upper bound without bisection on huge exact fractions: every
    # |f(k)| = 59^{K+1-k} <= 1 on k > K, so m_q <= 1 and rho_U <= 16 < 27 = 3^3
    check(rho_U <= 16, "[E] rho_U <= 16 (moments are at most 1 in eta units)")
    cbrt_U = Fr(3)
    check(cbrt_U ** 3 >= rho_U, "[E] cube-root upper bound 3")
    term = {}
    term["boundary"] = max(3 * EPS * SUP_PHI / sqrt_bracket(data[t]["var"][0])[0]
                           for t in ("S", "g"))
    term["be1"] = 2 * C1 * rho1 / sn[0]
    term["smooth3"] = Fr(1, 6) * rho_U / sn[0]
    term["trace"] = Fr(5, 12) * trmax * cbrt_U / sn[0]
    term["smooth4"] = Fr(13, 150) * rho4_U / n_L
    E2 = sum(term.values())
    check(term["boundary"] <= Fr(5523, 10 ** 6), "[E] boundary <= 0.005523")
    check(term["be1"] <= Fr(2, 10 ** 6), "[E] 1-D BE term <= 2e-6")
    check(term["smooth3"] <= Fr(1, 10 ** 6), "[E] smooth third-order term <= 1e-6")
    check(term["trace"] <= Fr(1, 10 ** 6), "[E] trace term <= 1e-6")
    check(term["smooth4"] <= Fr(1, 10 ** 12), "[E] fourth-order term <= 1e-12")
    check(E2 <= Fr(71, 10000), "[E] E <= 71/10000")
    check(E2 > Fr(55, 10000), "[E] E is not trivially small")
    check(Fr(13, 75) == 2 * Fr(13, 150),
          "[E] the displayed 13/75 is twice Lemma 3.1's (1/15)(13/10)")

    # ============================================================ [F]
    mark("[F] certified orthant chain")
    E = Fr(71, 10000)
    corr = max(rho["S"][1], -rho["S"][0]) / 5

    def q_bracket(c, Qlo, Qhi):
        return Phi_bracket(Qhi)[0] >= c and Phi_bracket(Qlo)[1] < c

    res = {}
    for u, Qlo, Qhi in ((3, Fr(111, 100), Fr(113, 100)),
                       (4, Fr(147, 100), Fr(148, 100)),
                       (2, Fr(65, 100), Fr(66, 100)),
                       (1, Fr(-2, 100), Fr(-1, 100))):
        p = Fr(1) - Fr(1, 2 ** u)
        c = p - E
        check(q_bracket(c, Qlo, Qhi), "[F] u=%d q bracket" % u)
        qlo = Qlo * Fr(9999, 10000)
        final = (Phi_bracket(qlo - d[0][1])[0] * Phi_bracket(qlo - d[1][1])[0]
                 - corr - E)
        res[u] = final
        if u == 3:
            check(final > Fr(22, 100), "[F] u=3 final > 22/100")
            check(final > Fr(2287, 10000), "[F] u=3 final > 0.2287 (exact rho)")
        if u == 4:
            check(final > Fr(1, 16), "[F] u=4 final > 1/16")
        if u == 2:
            check(final < Fr(1, 4), "[F] u=2 lower chain < 1/4")
        if u == 1:
            check(final < Fr(1, 2), "[F] u=1 lower chain < 1/2")
    Q2ub = Fr(66, 100) * Fr(10001, 10000)
    ub2 = (Phi_bracket(Q2ub - d[0][0])[1] * Phi_bracket(Q2ub - d[1][0])[1]
           - corr - E)
    check(ub2 < Fr(1, 4), "[F] u=2 upper chain < 1/4")
    Q1ub = Fr(-99, 10000)
    ub1 = (Phi_bracket(Q1ub - d[0][0])[1] * Phi_bracket(Q1ub - d[1][0])[1]
           - corr - E)
    check(ub1 < Fr(1, 2), "[F] u=1 upper chain < 1/2")
    q3 = Fr(111, 100) * Fr(9999, 10000)
    loose = (Phi_bracket(q3 - d[0][1])[0] * Phi_bracket(q3 - d[1][1])[0]
             - Fr(2, 1000) / 5 - E)
    check(Fr(22, 100) < loose < Fr(2287, 10000),
          "[F] coarse rho gives 0.2286 < 0.2287")
    check(res[3] > loose, "[F] exact rho is tighter")

    # ============================================================ [G]
    mark("[G] mutations")

    def d1_range_ok(dlo, dhi):
        return dlo > Fr(98, 100) and dhi < Fr(99, 100)

    check(d1_range_ok(d[0][0], d[0][1]), "[G] d_1 range holds")
    d1_alt = sqrt_bracket(Fr(2 * n_L))[0] * Delta / sqrt_bracket(data["S"]["var"][0])[1]
    check(not d1_range_ok(d1_alt, d1_alt + Fr(1, 10 ** 6)),
          "[G] n -> 2n breaks the d_1 range")
    check(not d1_range_ok(d[0][0] + 1, d[0][1] + 1), "[G] d_1 + 1 breaks the range")

    A_alt = [a_moment(dd, L, K + 1) for dd in range(5)]
    check(trunc(A_alt[0]) != A_PIN[0], "[G] K -> K+1 breaks the a_0 pin")
    check(trunc(-A[0]) != A_PIN[0], "[G] a_d -> -a_d breaks the a_0 pin")

    check(profile_tuple("g", frozenset({0, L - 2})) != PROF["2C"][1],
          "[G] second C at L-2 breaks the 2C profile")

    def rho_sign_ok(r):
        return r[0] > 0

    check(rho_sign_ok(rho["S"]), "[G] rho_S > 0 holds")
    check(not rho_sign_ok((-rho["S"][1], -rho["S"][0])),
          "[G] rho_S -> -rho_S breaks the sign check")

    def chain3(Ev, Q, d1v, d2v, cv):
        return (Phi_bracket(Q - d1v)[0] * Phi_bracket(Q - d2v)[0] - cv - Ev
                > Fr(1, 8))

    Q3 = Fr(111, 100) * Fr(9999, 10000)
    check(chain3(E, Q3, d[0][1], d[1][1], corr), "[G] chain3 holds")
    check(not chain3(Fr(1, 2), Q3, d[0][1], d[1][1], corr),
          "[G] E -> 1/2 breaks the chain")
    check(not chain3(E, Q3, d[0][1] + 1, d[1][1], corr),
          "[G] d_1 + 1 breaks the chain")

    check(q_bracket(Fr(7, 8) - E, Fr(111, 100), Fr(113, 100)),
          "[G] q bracket (1.11,1.13] holds")
    check(not q_bracket(Fr(7, 8) - E, Fr(1, 1), Fr(11, 10)),
          "[G] q bracket (1.00,1.10] breaks")

    def var_pin_ok(v):
        return trunc(v) == "0.047211698409"

    check(var_pin_ok(data["S"]["var"][0]), "[G] Var_S1 pin holds")
    check(not var_pin_ok(2 * data["S"]["var"][0]), "[G] 2 Var_S1 breaks the pin")
    check(not var_pin_ok(data["S"]["var"][0] + Fr(1, 10 ** 9)),
          "[G] Var_S1 + 1e-9 breaks the pin")

    eta_alt = Fr(59, 56) ** L / Fr(59) ** K
    check(eta_alt != eta, "[G] eta exponent mutation changes eta_L")

    swapped = (PROF["A"][1], PROF["A"][0])
    check(PROF["A"][0] == tuple(
        __import__("fractions").Fraction(q) for q in PINS["A"][0]), "[G] A^L pin exact")
    check(swapped[0] != PROF["A"][0], "[G] swapped A^L profiles differ")

    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
