#!/usr/bin/env python3
"""Finite verifier for x10-o7-berry-506.md (O7 berry, #506 milestone 2).

Exact integer / Fraction arithmetic only; no randomness; no floating point in
any decision; own code, no code shared with any other 506 verifier.

For the two-run pair S_L = A^{L+5}C, g_L = A^{L+12} C A^{L-2} C and the binding
pair of windows (w1, w2) = (B, A^L), B = C A^{L-2} C, it checks:

[A] setting pins: lengths, K_L, eta_L bracket, n_L, inert upper side, profiles;
[B] P_d(k) by the direct binomial formula against the coefficient recurrence,
    and the closed forms G_d, G2_d against the profile sums;
[C] full read enumeration at L = 2..4: every joint monomial
    M(a,b) = E[F_B^a F_{A^L}^b], a+b <= 4, for both truths;
[D] exact 2-D moments at L = 465 and L = 20000, pinned against the audited
    anti5 / orthant tables;
[E] the repaired two-dimensional Berry-Esseen error (anti5 Theorem 1 with the
    constants of its Sections 3/4/8, R-O7A5-2/R-O7A5-3);
[F] the two-coordinate exclusion (anti5 Theorem 2 analogue at the binding
    pair) and the ell* bracket with the joint orthant mass bracket;
[G] real semantic mutations, each killed by a named check.

Prints OK (count) at the end.  --quick skips the L = 20000 blocks (development
only); --show prints certified decimal brackets (never used in a decision).
"""
import os
import pickle
import sys
import time
from fractions import Fraction as Fr
from math import comb, isqrt

CHECKS = 0
BLOCK = ["?"]
BLOCK_COUNTS = {}
_T0 = time.time()
_CACHE_DIR = [None]
_LAWS = {}


def moments_for(L, nm, x):
    """All monomial moments of one truth at one length, with an optional disk cache."""
    if (L, nm) in _LAWS:
        return _LAWS[(L, nm)]
    cpath = os.path.join(_CACHE_DIR[0], "mom_%d_%s.pkl" % (L, nm)) if _CACHE_DIR[0] else None
    if cpath and os.path.exists(cpath):
        with open(cpath, "rb") as fh:
            saved = pickle.load(fh)
    else:
        mm = Moments(L, x)
        saved = {}
        for a in range(5):
            for b in range(5 - a):
                if a + b:
                    saved[(a, b)] = mm.M(a, b)
        if cpath:
            with open(cpath, "wb") as fh:
                pickle.dump(saved, fh)
    _LAWS[(L, nm)] = saved
    return saved


def check(cond, what=""):
    global CHECKS
    CHECKS += 1
    BLOCK_COUNTS[BLOCK[0]] = BLOCK_COUNTS.get(BLOCK[0], 0) + 1
    if not cond:
        raise AssertionError("FAILED [%s]: %s" % (BLOCK[0], what))
    return True


def checkeq(x, y, what=""):
    if x == y:
        return check(True, what)
    return check(False, "%s (values differ)" % what)


def mark(msg):
    try:
        rss = [l for l in open("/proc/self/status") if l.startswith("VmRSS")][0].split()[1]
    except Exception:
        rss = "?"
    print("[%7.1fs rss=%skB] %s" % (time.time() - _T0, rss, msg), file=sys.stderr, flush=True)


# ---------------------------------------------------------------- arithmetic
def sqrt_bracket(r):
    """r >= 0 Fraction -> (lo, hi) with lo <= sqrt(r) <= hi."""
    p, q = r.numerator, r.denominator
    s = isqrt(p * q)
    return Fr(s, q), Fr(s + 1, q)


def _icbrt(n):
    """floor cube root of a nonnegative integer (Newton, exact)."""
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            return x
        x = y


def cbrt_bracket(r):
    """r >= 0 Fraction -> (lo, hi) with lo <= r^(1/3) <= hi."""
    p, q = r.numerator, r.denominator
    s = _icbrt(p * q * q)
    return Fr(s, q), Fr(s + 1, q)


# pi brackets from the imported standard bounds 3.1392 <= pi <= 22/7 (be note)
PI_LO, PI_HI = Fr(31392, 10000), Fr(22, 7)
SQ2PI_LO = sqrt_bracket(2 * PI_LO)[0]
SQ2PI_HI = sqrt_bracket(2 * PI_HI)[1]
INV_SQ2PI_LO = 1 / SQ2PI_HI
INV_SQ2PI_HI = 1 / SQ2PI_LO


def exp_bracket(y, J=70):
    """y rational >= 0 -> (lo, hi) for e^y by Taylor with Lagrange remainder."""
    if y == 0:
        return Fr(1), Fr(1)
    T = Fr(0)
    term = Fr(1)
    for j in range(J + 1):
        T += term
        term = term * y / (j + 1)
    r = term
    assert r < Fr(1, 2)
    return T, T / (1 - r)


def phi_pdf_bracket(x):
    """(lo, hi) for phi(x) = exp(-x^2/2)/sqrt(2 pi), x rational."""
    elo, ehi = exp_bracket(-x * x / 2)
    return INV_SQ2PI_LO * elo, INV_SQ2PI_HI * ehi


def Phi_bracket(x):
    """(lo, hi) for the standard normal CDF at rational x (rigorous).

    x is first rounded outward to a 6-decimal rational (Phi is monotone), so
    the series never runs on the huge exact-moment denominators.
    """
    n6 = x * 10 ** 6
    xl = Fr(n6.numerator // n6.denominator, 10 ** 6)
    xh = Fr(-((-n6.numerator) // n6.denominator), 10 ** 6)
    return Phi_bracket_small(xl)[0], Phi_bracket_small(xh)[1]


def Phi_bracket_small(x):
    if x < 0:
        lo, hi = Phi_bracket_small(-x)
        return 1 - hi, 1 - lo
    if x <= 2:
        # Phi(x) = 1/2 + (1/sqrt(2pi)) sum_j (-1)^j x^(2j+1)/(2^j j! (2j+1))
        # alternating with decreasing terms for j >= 1 when 0 <= x <= 2
        J = 60
        s = Fr(0)
        fact = 1
        for j in range(J + 1):
            if j > 0:
                fact *= j
            s += Fr((-1) ** j) * x ** (2 * j + 1) / (2 ** j * fact * (2 * j + 1))
        rem = x ** (2 * J + 3) / (2 ** (J + 1) * fact * (J + 1) * (2 * J + 3))
        return Fr(1, 2) + INV_SQ2PI_LO * (s - rem), Fr(1, 2) + INV_SQ2PI_HI * (s + rem)
    # x > 2: Mills ratio, phi(x)(1/x - 1/x^3) <= Q(x) <= phi(x)/x
    plo, phi_ = phi_pdf_bracket(x)
    qlo = plo * (Fr(1) / x - Fr(1) / x ** 3)
    qhi = phi_ / x
    return 1 - qhi, 1 - qlo


def dec(s):
    """exact Fraction of a decimal string, including scientific notation."""
    exp = 0
    if "e" in s or "E" in s:
        s, e = s.lower().split("e")
        exp = int(e)
    if "." in s:
        ip, fp = s.split(".")
        v = Fr(int(ip + fp), 10 ** len(fp))
    else:
        v = Fr(int(s))
    return v * 10 ** exp if exp >= 0 else v / 10 ** (-exp)


# ---------------------------------------------------------------- the pair
ALPH = "ACGT"


def setup(L):
    K = L // 25
    H = L + 6
    M = 2 * L + 12
    eta = Fr(59, 56) ** L / Fr(59) ** (K + 1)
    n = 4 * M ** 4 * (M + 3)
    return K, H, M, eta, n


def truth_S(L):
    w = [0] * (L + 6)
    w[L + 5] = 1
    return w


def truth_g(L):
    w = [0] * (2 * L + 12)
    w[L + 12] = 1
    w[2 * L + 11] = 1
    return w


def Kprob(y, t):
    return Fr(19, 20) if y == t else Fr(1, 60)


def window_groups(x, L):
    """{(letter at r, letter at r+L-1, #C in the middle): multiplicity}."""
    n = len(x)
    xx = x + x
    pref = [0]
    for v in xx:
        pref.append(pref[-1] + v)
    d = {}
    for r in range(n):
        key = (xx[r], xx[r + L - 1], pref[r + L - 1] - pref[r + 1])
        d[key] = d.get(key, 0) + 1
    return d


class Moments:
    """Exact monomial moments M(a,b) = E_x[F_B^a F_{A^L}^b] for one truth."""

    def __init__(self, L, x):
        self.L = L
        self.x = x
        self.K = L // 25
        self.groups = window_groups(x, L)
        self.cache = {}
        self.memo = {}

    def A_prefix(self, nA, S, T):
        key = ("P", self.L, nA, S, T)
        c = self.cache
        if key in c:
            return c[key]
        term = Fr(1)
        res = Fr(0)
        for t in range(T + 1):
            res += term
            term = term * (nA - t) * S / ((t + 1) * 19)
        c[key] = res
        return res

    def middle_tail(self, nA, cC, S, Jm):
        key = ("T", self.L, nA, cC, S, Jm)
        c = self.cache
        if key in c:
            return c[key]
        full = (Fr(19, 20) + Fr(1, 20) * S) ** nA * (Fr(1, 60) + Fr(59, 60) * S) ** cC
        if Jm < 0:
            r = full
        elif Jm >= nA + cC:
            r = Fr(0)
        else:
            head = Fr(0)
            for i in range(min(cC, Jm) + 1):
                head += (comb(cC, i) * Fr(1, 60) ** (cC - i) * Fr(59, 60) ** i
                         * S ** i * self.A_prefix(nA, S, Jm - i))
            head *= Fr(19, 20) ** nA
            r = full - head
        c[key] = r
        return r

    def M(self, a, b):
        if a == 0 and b == 0:
            return Fr(1)
        if (a, b) in self.memo:
            return self.memo[(a, b)]
        L = self.L
        K = self.K
        sA = Fr(-1, 59) ** b
        sB = Fr(-1, 59) ** a
        S = sA * sB
        total = Fr(0)
        for (l0, l1, cC), mult in self.groups.items():
            nA = (L - 2) - cC
            ep = {}
            for Y0 in ALPH:
                w0 = Kprob(Y0, "A" if l0 == 0 else "C")
                e1a = 0 if Y0 == "A" else 1
                e2a = 0 if Y0 == "C" else 1
                for Y1 in ALPH:
                    w1 = Kprob(Y1, "A" if l1 == 0 else "C")
                    e1 = e1a + (0 if Y1 == "A" else 1)
                    e2 = e2a + (0 if Y1 == "C" else 1)
                    ep[(e1, e2 - e1)] = ep.get((e1, e2 - e1), Fr(0)) + w0 * w1
            for (e1, delta), wgt in ep.items():
                J = -10 ** 9
                if b > 0:
                    J = max(J, K)
                if a > 0:
                    J = max(J, K - delta)
                tail = self.middle_tail(nA, cC, S, J - e1)
                total += mult * wgt * sB ** delta * S ** e1 * tail
        v = Fr(59, 56) ** ((a + b) * L) * total / len(self.x)
        self.memo[(a, b)] = v
        return v


# ---------------------------------------------------------------- 1-D inputs
def pcoeffs(L, d):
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
    return A, 20 ** (L - d) * 60 ** d


def one_window_moments(L, dmax=3):
    """G_d = E[F_w | clean distance d], G2_d = E[F_w^2 | ...], d <= dmax.

    For large L the coefficients are generated by the recurrence
    (k+1) 19 c_{k+1} = (L + 1120 d - 1122 k) c_k + 59 (L-k+1) c_{k-1}
    (m0pair Section 4) and only k <= K_L is summed, so no O(L) coefficient
    array is materialised.
    """
    K = L // 25
    alpha = Fr(59, 56) ** L
    G, G2 = [], []
    for d in range(dmax + 1):
        if L <= 200:
            A, den = pcoeffs(L, d)
            head = sum(Fr(A[k], den) * Fr(-1, 59) ** k for k in range(K + 1))
            A2 = Fr(19, 20) + Fr(1, 20) / 59 ** 2
            B2 = Fr(1, 60) + Fr(59, 60) / 59 ** 2
            head2 = sum(Fr(A[k], den) * Fr(1, 59) ** (2 * k) for k in range(K + 1))
        else:
            den = 20 ** (L - d) * 60 ** d
            ck = Fr(19 ** (L - d), den)
            head = ck
            head2 = ck
            prev = Fr(0)
            for k in range(0, K):
                nxt = ((L + 1120 * d - 1122 * k) * ck + 59 * (L - k + 1) * prev) / (19 * (k + 1))
                prev, ck = ck, nxt
                head += ck * Fr(-1, 59) ** (k + 1)
                head2 += ck * Fr(1, 59) ** (2 * (k + 1))
            A2 = Fr(19, 20) + Fr(1, 20) / 59 ** 2
            B2 = Fr(1, 60) + Fr(59, 60) / 59 ** 2
        full1 = Fr(56, 59) ** L if d == 0 else Fr(0)
        G.append(alpha * (full1 - head))
        G2.append(alpha ** 2 * (A2 ** (L - d) * B2 ** d - head2))
    return G, G2


# ---------------------------------------------------------------- main
def main():
    quick = "--quick" in sys.argv
    show = "--show" in sys.argv
    if "--cache" in sys.argv:
        _CACHE_DIR[0] = sys.argv[sys.argv.index("--cache") + 1]
        os.makedirs(_CACHE_DIR[0], exist_ok=True)
    out = []

    # =================================================================== [A]
    BLOCK[0] = "A"
    mark("A start")
    LS = [465, 20000]
    data = {}
    for L in LS:
        K, H, M, eta, n = setup(L)
        checkeq(K, L // 25, "[A] K_L")
        checkeq(H, L + 6, "[A] h")
        checkeq(M, 2 * L + 12, "[A] m")
        checkeq(M, 2 * H, "[A] m = 2h")
        check(n > 0, "[A] n_L > 0")
        check(eta * M < 1, "[A] eta_L < 1/B_L (inert upper side)")
        xS, xg = truth_S(L), truth_g(L)
        checkeq(sum(xS), 1, "[A] one C in S")
        checkeq(sum(xg), 2, "[A] two C's in g")
        checkeq(len(xS) - L, 6, "[A] h - L = 6")
        checkeq(len(xg) - L, L + 12, "[A] m - L = L+12")
        checkeq(sum(window_groups(xS, L).values()), H, "[A] S start multiplicities")
        checkeq(sum(window_groups(xg, L).values()), M, "[A] g start multiplicities")
        data[L] = dict(K=K, H=H, M=M, eta=eta, n=n, xS=xS, xg=xg)
    eta = data[20000]["eta"]
    check(dec("6.71786e-966") <= eta <= dec("6.71787e-966"), "[A] eta_L pin at 20000")
    checkeq(data[20000]["n"], 410245525631200707804160, "[A] n_L at 20000")
    checkeq(data[465]["n"], 2976428202914880, "[A] n_L at 465 (anti5)")

    # =================================================================== [B]
    BLOCK[0] = "B"
    mark("B start")
    for L in [4, 7, 12]:
        for d in range(0, min(3, L) + 1):
            A, den = pcoeffs(L, d)
            c = [Fr(0)] * (L + 1)
            c[0] = Fr(A[0], den)
            for k in range(0, L):
                prev = c[k - 1] if k >= 1 else Fr(0)
                c[k + 1] = ((L + 1120 * d - 1122 * k) * c[k] + 59 * (L - k + 1) * prev) / (19 * (k + 1))
            checkeq(c, [Fr(v, den) for v in A], "[B] P_d recurrence L=%d d=%d" % (L, d))
            checkeq(sum(c), Fr(1), "[B] P_d normalisation L=%d d=%d" % (L, d))
    for L in LS:
        d = data[L]
        G, G2 = one_window_moments(L)
        mm_s = moments_for(L, "S", d["xS"])
        mm_g = moments_for(L, "g", d["xg"])
        prof = {
            "A^L": ((6, L, 0, 0), (13, 2 * L - 2, 1, 0), L + 6, 2 * L + 12),
            "B": ((0, 2, 6, L - 2), (1, 2, 13, 2 * L - 4), L + 6, 2 * L + 12),
        }
        for nm, (ps, pg, hs, mg) in prof.items():
            muS = sum(Fr(ps[i], hs) * G[i] for i in range(4))
            muG = sum(Fr(pg[i], mg) * G[i] for i in range(4))
            e2S = sum(Fr(ps[i], hs) * G2[i] for i in range(4))
            if nm == "A^L":
                checkeq(mm_s[(0, 1)], muS, "[B] mu_S(A^L) closed form L=%d" % L)
                checkeq(mm_g[(0, 1)], muG, "[B] mu_g(A^L) closed form L=%d" % L)
                checkeq(mm_s[(0, 2)], e2S, "[B] E_S[(A^L)^2] closed form L=%d" % L)
            else:
                checkeq(mm_s[(1, 0)], muS, "[B] mu_S(B) closed form L=%d" % L)
                checkeq(mm_g[(1, 0)], muG, "[B] mu_g(B) closed form L=%d" % L)
                checkeq(mm_s[(2, 0)], e2S, "[B] E_S[B^2] closed form L=%d" % L)

    # =================================================================== [C]
    BLOCK[0] = "C"
    mark("C start (brute force)")
    from itertools import product
    for L in [2, 3, 4]:
        K = L // 25
        alpha = Fr(59, 56) ** L
        for nm, x in [("S", truth_S(L)), ("g", truth_g(L))]:
            nstart = len(x)
            joint = {}
            for r in range(nstart):
                for Y in product("ACGT", repeat=L):
                    pr = Fr(1)
                    for i in range(L):
                        pr *= Kprob(Y[i], "A" if x[(r + i) % nstart] == 0 else "C")
                    kA = sum(1 for i in range(L) if Y[i] != "A")
                    kB = kA + sum((0 if Y[i] == "C" else 1) - (0 if Y[i] == "A" else 1)
                                  for i in (0, L - 1))
                    joint[(kA, kB)] = joint.get((kA, kB), Fr(0)) + pr / nstart
            checkeq(sum(joint.values()), Fr(1), "[C] joint law normalisation L=%d %s" % (L, nm))
            mm = Moments(L, x)

            def f(k, alpha=alpha, K=K):
                return Fr(0) if k <= K else alpha * Fr(-1, 59) ** k

            for a in range(5):
                for b in range(5 - a):
                    if a + b == 0:
                        continue
                    bf = sum(pr * f(kB) ** a * f(kA) ** b for (kA, kB), pr in joint.items())
                    checkeq(mm.M(a, b), bf, "[C] M(%d,%d) brute force L=%d %s" % (a, b, L, nm))

    # =================================================================== [D]
    BLOCK[0] = "D"
    mark("D start (exact 2-D moments)")
    mom = {}
    for L in LS:
        if quick and L == 20000:
            continue
        d = data[L]
        for nm in ("S", "g"):
            law = moments_for(L, nm, d["xS"] if nm == "S" else d["xg"])
            for (a, b), v in law.items():
                mom[(L, nm, a, b)] = v
            mark("D: moments %s at L=%d available" % (nm, L))

    def sc(L, nm, a, b):
        return mom[(L, nm, a, b)] / data[L]["eta"] ** (a + b)

    def in_dec(v, lo, hi, what):
        check(dec(lo) <= v <= dec(hi), what + " (outside [%s,%s])" % (lo, hi))

    if 465 in LS:
        L = 465
        for nm, a, b, lo, hi, what in [
            ("S", 0, 2, "0.047211698409", "0.047211698410", "Var_S(A^L)"),
            ("S", 2, 0, "0.028012500704", "0.028012500705", "Var_S(B)"),
            ("g", 0, 2, "0.047211675577", "0.047211675578", "Var_g(A^L)"),
            ("g", 2, 0, "0.028012477712", "0.028012477713", "Var_g(B)"),
        ]:
            m = sc(L, nm, a, b)
            mu = sc(L, nm, 0, 1) if a == 0 else sc(L, nm, 1, 0)
            in_dec(m - mu * mu, lo, hi, "[D] anti5 pin " + what)
        in_dec(sc(465, "S", 1, 1) - sc(465, "S", 0, 1) * sc(465, "S", 1, 0),
               "0.00005922693038", "0.00005922693039", "[D] anti5 pin Cov_S")
        in_dec(sc(465, "g", 1, 1) - sc(465, "g", 0, 1) * sc(465, "g", 1, 0),
               "-0.00003287638044", "-0.00003287638043", "[D] anti5 pin Cov_g")
        in_dec(sc(465, "S", 0, 1), "-0.048534174683", "-0.048534174682", "[D] anti5 pin mu_S(A^L)")
        cS = sc(465, "S", 1, 1) - sc(465, "S", 0, 1) * sc(465, "S", 1, 0)
        cg = sc(465, "g", 1, 1) - sc(465, "g", 0, 1) * sc(465, "g", 1, 0)
        rS = cS / (sqrt_bracket(sc(465, "S", 0, 2) - sc(465, "S", 0, 1) ** 2)[1]
                  * sqrt_bracket(sc(465, "S", 2, 0) - sc(465, "S", 1, 0) ** 2)[1])
        rg = cg / (sqrt_bracket(sc(465, "g", 0, 2) - sc(465, "g", 0, 1) ** 2)[1]
                  * sqrt_bracket(sc(465, "g", 2, 0) - sc(465, "g", 1, 0) ** 2)[1])
        in_dec(rS, "0.0016286", "0.0016287", "[D] anti5 pin rho_S")
        in_dec(rg, "-0.000905", "-0.000904", "[D] anti5 pin rho_g")
        in_dec(sc(465, "g", 0, 1), "-0.048534170744", "-0.048534170743", "[D] anti5 pin mu_g(A^L)")
    if not quick:
        L = 20000
        in_dec(sc(L, "S", 0, 1), "-2.338960e-12", "-2.338950e-12", "[D] orthant pin mu_S(A^L)")
        in_dec(sc(L, "S", 1, 0), "-1.508590e-12", "-1.508580e-12", "[D] orthant pin mu_S(B)")
        in_dec(sc(L, "g", 1, 0), "-1.508600e-12", "-1.508590e-12", "[D] orthant pin mu_g(B)")
        for lo, hi, what in [("1.545907e-6", "1.545908e-6", "sd_S(A^L)"),
                             ("1.241564e-6", "1.241565e-6", "sd_S(B)")]:
            if what == "sd_S(A^L)":
                br = sqrt_bracket(sc(L, "S", 0, 2) - sc(L, "S", 0, 1) ** 2)
            else:
                br = sqrt_bracket(sc(L, "S", 2, 0) - sc(L, "S", 1, 0) ** 2)
            in_dec(br[0], lo, hi, "[D] orthant pin %s lo" % what)
            in_dec(br[1], lo, hi, "[D] orthant pin %s hi" % what)
        in_dec((mom[(L, "g", 0, 1)] - mom[(L, "S", 0, 1)]) / data[L]["eta"],
               "-2.723960e-18", "-2.723950e-18", "[D] orthant pin D_A")

    # =================================================================== [E]
    BLOCK[0] = "E"
    mark("E start (2-D Berry-Esseen error)")
    C1 = Fr(4748, 10000)
    SUP_PHI = Fr(2, 5)
    be = {}

    def poly_expect(m, coef):
        tot = Fr(0)
        for (i, j), c in coef.items():
            if i == 0 and j == 0:
                tot += c
            else:
                tot += c * m[(i, j)]
        return tot

    def shifted_monomials(pB, pA, i, j):
        outd = {}
        for s in range(i + 1):
            for t in range(j + 1):
                c = comb(i, s) * comb(j, t) * (-pB) ** (i - s) * (-pA) ** (j - t)
                outd[(s, t)] = outd.get((s, t), Fr(0)) + c
        return outd

    for L in LS:
        if quick and L == 20000:
            continue
        d = data[L]
        n = d["n"]
        sqn_lo = Fr(isqrt(n))
        for nm in ("S", "g"):
            mB = mom[(L, nm, 1, 0)]
            mA = mom[(L, nm, 0, 1)]
            vB = mom[(L, nm, 2, 0)] - mB * mB
            vA = mom[(L, nm, 0, 2)] - mA * mA
            cv = mom[(L, nm, 1, 1)] - mB * mA
            check(vB > 0 and vA > 0, "[E] positive variances L=%d %s" % (L, nm))
            check(vA * vB - cv * cv > 0, "[E] positive determinant L=%d %s" % (L, nm))
            m = {(a, b): mom[(L, nm, a, b)] for a in range(5) for b in range(5 - a) if a + b}
            e4B = poly_expect(m, shifted_monomials(mB, mA, 4, 0))
            e4A = poly_expect(m, shifted_monomials(mB, mA, 0, 4))
            e22 = poly_expect(m, shifted_monomials(mB, mA, 2, 2))
            rho4 = e4B + 2 * e22 + e4A
            # E|X_i|^3 <= 2 eta Var_i (be Section 2: |F-mu| <= 2 eta), hence
            # E|X|^3 <= 4 sum_i E|X_i|^3 <= 8 eta (vB + vA) and
            # E|X_1|^3/sigma_1^3 <= 2 eta / sigma_1.
            rho3_ub = 8 * d["eta"] * (vB + vA)
            check(rho4 > 0 and rho3_ub > 0, "[E] positive absolute moments L=%d %s" % (L, nm))
            sB, sA = sqrt_bracket(vB), sqrt_bracket(vA)
            rho1 = 2 * d["eta"] / sB[0]
            eps = d["eta"] / 10 ** 30
            t1 = 3 * eps * SUP_PHI / sB[0]
            t2 = 2 * C1 * rho1 / sqn_lo
            t3 = Fr(1, 6) * rho3_ub / sqn_lo
            t4 = Fr(5, 12) * (vB + vA) * cbrt_bracket(rho3_ub)[1] / sqn_lo
            t5 = Fr(13, 75) * rho4 / n
            E = t1 + t2 + t3 + t4 + t5
            be[(L, nm)] = dict(E=E, t1=t1, t2=t2, t3=t3, t4=t4, t5=t5,
                              mB=mB, mA=mA, vB=vB, vA=vA, cv=cv, rho1=rho1,
                              rho3_ub=rho3_ub, rho4=rho4,
                              sB=sB[0], sA=sA[0], rB=2 * d["eta"] / sB[0], rA=2 * d["eta"] / sA[0])
            check(E < Fr(1, 100), "[E] E_2D < 1/100 L=%d %s" % (L, nm))
            if L == 465:
                check(dec("2.0e-7") < E < dec("2.08e-7"), "[E] E_2D pin at 465 %s" % nm)
            else:
                check(dec("2.38e-6") < E < dec("2.389e-6"), "[E] E_2D pin at 20000 %s" % nm)
    if show:
        for (L, nm), v in be.items():
            out.append((L, nm, "E_2D <= %.6e  (terms %.3e %.3e %.3e %.3e %.3e)"
                        % (float(v["E"]), float(v["t1"]), float(v["t2"]), float(v["t3"]),
                           float(v["t4"]), float(v["t5"]))))

    # =================================================================== [F]
    BLOCK[0] = "F"
    mark("F start (decision)")
    decisions = {}
    for L in LS:
        if quick and L == 20000:
            continue
        d = data[L]
        n = d["n"]
        isq = isqrt(n)
        bS, bg = be[(L, "S")], be[(L, "g")]
        mark("F: L=%d thresholds" % L)
        zT = Fr(6, 5)
        zU = Fr(11, 10) * Fr(isq + 1, isq)
        for w, vv in (("B", bg["vB"]), ("A^L", bg["vA"])):
            sd_g = sqrt_bracket(vv)[0]  # lower bracket: eps_g is then an upper bound
            eps_g = 2 * d["eta"] / (sd_g * Fr(isq))
            check(Phi_bracket(zT)[0] - eps_g >= Fr(7, 8), "[F] QT hypothesis at %s L=%d" % (w, L))
            check(Phi_bracket(zU)[1] + eps_g < Fr(7, 8), "[F] reverse BE at %s L=%d" % (w, L))
        # two-coordinate exclusion: every pair threshold with Pr_g >= 7/8 has Pr_S >= 1/8
        cq = Fr(7, 8) - bg["E"]
        q_lo, q_hi = Fr(1), Fr(2)
        for _ in range(60):
            mid = (q_lo + q_hi) / 2
            if Phi_bracket(mid)[0] > cq:
                q_hi = mid
            else:
                q_lo = mid
        check(Phi_bracket(q_lo)[0] <= cq, "[F] q_lo bracket L=%d" % L)
        check(Phi_bracket(q_hi)[1] >= cq, "[F] q_hi bracket L=%d" % L)
        # sd_g / sd_S, the ratio that enters the standardised mean d_i - q s_{g,i}
        sBg = (sqrt_bracket(bg["vB"])[0] / sqrt_bracket(bS["vB"])[1],
               sqrt_bracket(bg["vB"])[1] / sqrt_bracket(bS["vB"])[0])
        sAg = (sqrt_bracket(bg["vA"])[0] / sqrt_bracket(bS["vA"])[1],
               sqrt_bracket(bg["vA"])[1] / sqrt_bracket(bS["vA"])[0])
        DeltaB = bg["mB"] - bS["mB"]
        DeltaA = bg["mA"] - bS["mA"]

        def d_bracket(Delta, sd_lo):
            if Delta >= 0:
                return Fr(isq) * Delta / sd_lo, Fr(isq + 1) * Delta / sd_lo
            return Fr(isq + 1) * Delta / sd_lo, Fr(isq) * Delta / sd_lo

        dB_lo, dB_hi = d_bracket(DeltaB, bS["sB"])
        dA_lo, dA_hi = d_bracket(DeltaA, bS["sA"])
        check(dB_lo <= dB_hi and dA_lo <= dA_hi, "[F] d brackets ordered L=%d" % L)
        xB = q_lo * sBg[0] - dB_hi
        xA = q_lo * sAg[0] - dA_hi
        rho_hi = abs(bS["cv"]) / (bS["sB"] * bS["sA"])
        check(rho_hi <= Fr(1, 2), "[F] |rho_S| <= 1/2 L=%d" % L)
        corr = rho_hi / 5
        excl_lo = Phi_bracket(xB)[0] * Phi_bracket(xA)[0] - corr - bS["E"]
        check(excl_lo > Fr(1, 8), "[F] two-coordinate exclusion > 1/8 L=%d" % L)
        mark("F: L=%d exclusion done" % L)
        decisions[L] = dict(excl_lo=excl_lo, q_lo=q_lo, dB_hi=dB_hi, dA_hi=dA_hi,
                           sBg=sBg[0], sAg=sAg[0], corr=corr)
        # ell* bracket and joint orthant mass bracket at ell*
        tB = bg["mB"] - zT * sqrt_bracket(bg["vB"])[1] / Fr(isq)
        tA = bg["mA"] - zT * sqrt_bracket(bg["vA"])[1] / Fr(isq)
        UB = bg["mB"] - zU * sqrt_bracket(bg["vB"])[1] / Fr(isq)
        UA = bg["mA"] - zU * sqrt_bracket(bg["vA"])[1] / Fr(isq)
        check(tB <= UB and tA <= UA, "[F] threshold order L=%d" % L)

        def zS_bracket(ell, w):
            """(lo, hi) for z = sqrt(n)(ell - phi_S)/sd_S."""
            if w == "B":
                y, slo, shi = ell - bS["mB"], bS["sB"], sqrt_bracket(bS["vB"])[1]
            else:
                y, slo, shi = ell - bS["mA"], bS["sA"], sqrt_bracket(bS["vA"])[1]
            if y >= 0:
                return Fr(isq) * y / shi, Fr(isq + 1) * y / slo
            return Fr(isq + 1) * y / shi, Fr(isq) * y / slo

        zUB = zS_bracket(UB, "B")
        zUA = zS_bracket(UA, "A^L")
        ztB = zS_bracket(tB, "B")
        ztA = zS_bracket(tA, "A^L")
        E1B = C1 * bS["rB"] / Fr(isq)
        E1A = C1 * bS["rA"] / Fr(isq)
        PUBh, PUAh = Phi_bracket(zUB[1]), Phi_bracket(zUA[1])
        PUBl, PUAl = Phi_bracket(zUB[0]), Phi_bracket(zUA[0])
        PtBh, PtAh = Phi_bracket(ztB[1]), Phi_bracket(ztA[1])
        PtBl, PtAl = Phi_bracket(ztB[0]), Phi_bracket(ztA[0])
        mass_lo = (1 - PUBh[1] - PUAh[1] + PUBl[0] * PUAl[0]
                   - corr - bS["E"] - E1B - E1A)
        mass_hi = (1 - PtBl[0] - PtAl[0] + PtBh[1] * PtAh[1]
                   + corr + bS["E"] + E1B + E1A)
        check(mass_lo > Fr(1, 8), "[F] joint orthant mass lower bracket > 1/8 L=%d" % L)
        if L == 465:
            check(excl_lo > dec("0.270"), "[F] exclusion pin at 465")
            check(mass_lo > dec("0.2300") and mass_hi < dec("0.2746"), "[F] mass pin at 465")
            check(dB_hi > dec("1.2841") and dB_hi < dec("1.2842"), "[F] d_B pin at 465")
            check(dA_hi > dec("0.9891") and dA_hi < dec("0.9892"), "[F] d_A pin at 465")
        else:
            check(excl_lo > dec("0.977"), "[F] exclusion pin at 20000")
            check(mass_lo > dec("0.971") and mass_hi < dec("0.9932"), "[F] mass pin at 20000")
            check(dB_hi > dec("-1.405245") and dB_hi < dec("-1.405243"), "[F] d_B pin at 20000")
            check(dA_hi > dec("-1.128595") and dA_hi < dec("-1.128593"), "[F] d_A pin at 20000")
        check(mass_hi <= 1 + Fr(1, 100), "[F] joint orthant mass upper bracket <= 1 L=%d" % L)
        decisions[L].update(mass_lo=mass_lo, mass_hi=mass_hi, zUB=zUB[0], zUA=zUA[0],
                            tB=tB, tA=tA, UB=UB, UA=UA)
        mark("F: L=%d mass bracket done" % L)
        if show:
            out.append((L, "two-coord exclusion >= %.9f" % float(excl_lo)))
            out.append((L, "orthant mass at ell* in [%.9f, %.9f]" % (float(mass_lo), float(mass_hi))))
            out.append((L, "z_S(U) = (%.6f, %.6f)" % (float(zUB[0]), float(zUA[0]))))
            out.append((L, "d_hi = (%.6f, %.6f), q_lo = %.6f" % (float(dB_hi), float(dA_hi), float(q_lo))))

    # =================================================================== [G]
    BLOCK[0] = "G"
    mark("G start (mutations)")
    # m1: K_L -> K_L + 1 in the d = 0 truncated tail is killed by the closed form
    L = 465
    Sm = Fr(-1, 59)
    n_mid = L - 2

    def tail_d0(Kx):
        return ((Fr(19, 20) + Fr(1, 20) * Sm) ** n_mid
                - Fr(19, 20) ** n_mid * sum(comb(n_mid, t) * Fr(1, 19) ** t * Sm ** t
                                            for t in range(Kx + 1)))

    G, G2 = one_window_moments(L)
    check(tail_d0(18) != tail_d0(19), "[G] m1 K_L -> K_L+1 changes the middle tail")
    # m2: n -> B^4 (B+3) (drop the factor 4) is killed by the n_L pin
    M20 = data[20000]["M"]
    check(M20 ** 4 * (M20 + 3) != data[20000]["n"], "[G] m2 n without the 4 differs")
    checkeq(data[20000]["n"], 4 * M20 ** 4 * (M20 + 3), "[G] m2 n pin exact")
    # m3: sign flip in the alternating sum of the closed form
    A0, den0 = pcoeffs(L, 0)
    head_plus = sum(Fr(A0[k], den0) * Fr(1, 59) ** k for k in range(L // 25 + 1))
    head_minus = sum(Fr(A0[k], den0) * Fr(-1, 59) ** k for k in range(L // 25 + 1))
    check(head_plus != head_minus, "[G] m3 sign flip changes the truncated head")
    checkeq(G[0], Fr(59, 56) ** L * (Fr(56, 59) ** L - head_minus), "[G] m3 G_0 uses the minus sign")
    # m4: Cov_S -> -Cov_S is killed by the anti5 pin
    cv = sc(465, "S", 1, 1) - sc(465, "S", 0, 1) * sc(465, "S", 1, 0)
    check(cv > 0, "[G] m4 Cov_S > 0")
    check(not (dec("0.00005922693038") <= -cv <= dec("0.00005922693039")),
          "[G] m4 -Cov_S outside the pin")
    # m5: a wrong quantile q = 1/2 in the exclusion chain makes the bound fail
    if 465 in decisions:
        dd = decisions[L]
        xB_alt = Fr(1, 2) * dd["sBg"] - dd["dB_hi"]
        xA_alt = Fr(1, 2) * dd["sAg"] - dd["dA_hi"]
        alt = Phi_bracket(xB_alt)[0] * Phi_bracket(xA_alt)[0] - dd["corr"] - be[(L, "S")]["E"]
        check(alt <= Fr(1, 8), "[G] m5 q = 1/2 breaks the exclusion")
        check(dd["excl_lo"] > Fr(1, 8), "[G] m5 the true q keeps the exclusion")
    # m6: eta without the 59^{-(K+1)} exponent is killed by the eta pin at 20000
    eta_alt = Fr(59, 56) ** 20000 / Fr(59) ** 800
    check(not (dec("6.71786e-966") <= eta_alt <= dec("6.71787e-966")),
          "[G] m6 eta with exponent K is outside the pin")

    # =================================================================== report
    BLOCK[0] = "?"
    mark("done")
    for line in out:
        print(line)
    if quick:
        assert BLOCK_COUNTS == {"A": 27, "B": 36, "C": 90, "D": 10, "E": 10, "F": 16, "G": 10}, BLOCK_COUNTS
    else:
        assert BLOCK_COUNTS == {"A": 27, "B": 36, "C": 90, "D": 18, "E": 20, "F": 32, "G": 10}, BLOCK_COUNTS
    print("OK (%d exact checks)" % CHECKS)
    print("block counts: " + " ".join("%s=%d" % (k, BLOCK_COUNTS[k]) for k in sorted(BLOCK_COUNTS)))


if __name__ == "__main__":
    main()
