#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-berry-506.md (O7 berry, #506 milestone 2).

NO CODE SHARED with verify_506_x10_o7_berry.py or any other 506 verifier.
The route here is different in every computational step:

  * starts are grouped by (true letter at 0, true letter at L-1, #C middle);
  * the middle mismatch count has law Bin(n_A, 1/20) + Bin(c_C, 59/60);
  * the coefficients M_m of (19+x)^{n_A} (1+59x)^{c_C} come from the exact
    integer recurrence
        19(k+1) M_{k+1} = (n_A + 1121 c_C - 1122 k) M_k
                          + 59 (n_A + c_C - k + 1) M_{k-1}
    (from the logarithmic derivative; exact division asserted at every
    step), so only O(K_L) big integers are ever formed;
  * a truncated head is the integer prefix sum
        A_t(J) = sum_{m<=J} M_m (-1)^{tm} 59^{t(J-m)} ,
    and E[z^m 1[m > J]] = (full numerator - A_t(J) 59^{t(N-J)}) /
    (59^{tN} 20^{n_A} 60^{c_C}) with z = (-1/59)^t and N = n_A + c_C, so no
    O(L) coefficient array is stored either.

All arithmetic is exact (integers / Fractions); no randomness; no floating
point in any decision; every block failure is fatal; the block counts are
pinned; no substring matching of documents.

Blocks:
  [A] setting pins (K_L, h, m, eta_L < 1/B_L, n_L, truth laws, start counts)
  [B] P_d recurrence at small L + the mw profile identity at 465 and 20000
  [C] brute-force full read enumeration at L = 2,3,4 (14 monomials, both truths)
  [D] exact 2-D moments at 465 and 20000 + the note's table pins
  [E] repaired anti5 Theorem 1 error E_2D + the note's pins
  [F] two-coordinate exclusion, ell* joint mass bracket, d_i/z_S(U) pins
  [G] semantic mutations (>= 10, statement-level included)

Prints OK (count) at the end.  --quick skips the L = 20000 blocks.
"""

import sys
import time
from fractions import Fraction as Fr
from math import comb, isqrt

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(4000000)  # decimal display of exact big integers

CHECKS = 0
BLOCK = ["?"]
BLOCK_COUNTS = {}
_T0 = time.time()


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


# ---------------------------------------------------------------- bracketing
def sqrt_bracket(r):
    """r >= 0 Fraction -> (lo, hi) with lo <= sqrt(r) <= hi."""
    p, q = r.numerator, r.denominator
    s = isqrt(p * q)
    return Fr(s, q), Fr(s + 1, q)


def _icbrt(n):
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            return x
        x = y


def cbrt_bracket(r):
    p, q = r.numerator, r.denominator
    s = _icbrt(p * q * q)
    return Fr(s, q), Fr(s + 1, q)


PI_LO, PI_HI = Fr(31392, 10000), Fr(22, 7)
SQ2PI_LO = sqrt_bracket(2 * PI_LO)[0]
SQ2PI_HI = sqrt_bracket(2 * PI_HI)[1]
INV_SQ2PI_LO = 1 / SQ2PI_HI
INV_SQ2PI_HI = 1 / SQ2PI_LO


def exp_bracket(y, J=70):
    """(lo, hi) for exp(y), y a Fraction (Taylor + geometric remainder)."""
    if y == 0:
        return Fr(1), Fr(1)
    T = Fr(0)
    term = Fr(1)
    for j in range(J + 1):
        T += term
        term = term * y / (j + 1)
    r = term
    assert abs(r) < Fr(1, 2)
    lo = T
    hi = T / (1 - abs(r)) if T >= 0 else T * (1 - abs(r))
    if T >= 0:
        return lo, hi
    # alternating-series style: remaining tail has the sign of the first term
    return T + r / (1 - abs(r)) if r < 0 else T, T


def phi_pdf_bracket(x):
    elo, ehi = exp_bracket(-x * x / 2)
    return INV_SQ2PI_LO * elo, INV_SQ2PI_HI * ehi


def Phi_bracket(x):
    """(lo, hi) for the standard normal CDF, x rounded outward to a 1e-6 grid."""
    n6 = x * 10 ** 6
    xl = Fr(n6.numerator // n6.denominator, 10 ** 6)
    xh = Fr(-((-n6.numerator) // n6.denominator), 10 ** 6)
    return Phi_bracket_small(xl)[0], Phi_bracket_small(xh)[1]


def Phi_bracket_small(x):
    if x < 0:
        lo, hi = Phi_bracket_small(-x)
        return 1 - hi, 1 - lo
    if x >= 8:
        # 1 - Phi(8) <= phi(8)/8 < 1e-15
        return 1 - Fr(1, 10 ** 15), Fr(1)
    if x <= 2:
        J = 60
        s = Fr(0)
        term = x  # j = 0: x
        for j in range(J + 1):
            s += term
            # term_{j+1} / term_j = -x^2 (2j+1) / (2 (j+1) (2j+3))
            term = -term * x * x * (2 * j + 1) / (2 * (j + 1) * (2 * j + 3))
        rem = abs(term)
        return Fr(1, 2) + INV_SQ2PI_LO * (s - rem), Fr(1, 2) + INV_SQ2PI_HI * (s + rem)
    plo, phi_ = phi_pdf_bracket(x)
    qlo = plo * (Fr(1) / x - Fr(1) / x ** 3)
    qhi = phi_ / x
    return 1 - qhi, 1 - qlo


# ---------------------------------------------------------------- decimals
def dec(s):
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


def unit(s):
    """Value of the last displayed digit of the decimal string s."""
    s = s.strip().lower()
    if "e" in s:
        mant, e = s.split("e")
        e = int(e)
    else:
        mant, e = s, 0
    f = len(mant.split(".")[1]) if "." in mant else 0
    return Fr(1, 10 ** f) * Fr(10) ** e


def fmt(v, sig=12):
    """Significant-digit decimal display of a Fraction (display only)."""
    if v == 0:
        return "0"
    neg = v < 0
    v = abs(v)
    p, q = v.numerator, v.denominator
    e = len(str(p)) - len(str(q))

    def ge(e):
        return v >= Fr(10) ** e if e >= 0 else v >= Fr(1, 10 ** (-e))

    while not ge(e):
        e -= 1
    while ge(e + 1):
        e += 1
    x = v / Fr(10) ** e
    digs = []
    for _ in range(sig):
        d = int(x)
        digs.append(str(d))
        x = (x - d) * 10
    return ("-" if neg else "") + digs[0] + "." + "".join(digs[1:]) + "e%d" % e


def pin(v, s, what):
    """The note displays s; v must agree to the displayed precision (within
    one unit of the last digit, allowing either rounding or truncation)."""
    u = unit(s)
    ok = abs(v - dec(s)) < u
    check(ok, "%s: note has %s, computed %s" % (what, s, fmt(v)))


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


def end_table(l0, l1):
    """Joint law of endpoint contributions (e_A, e_B) for the two endpoint
    true letters l0, l1 (0 = A, 1 = C).  e_A = 1[Y != A] (w = A^L),
    e_B = 1[Y != C] (w = B = C A^{L-2} C)."""
    def one(clean):
        pA = Fr(19, 20) if clean == 0 else Fr(1, 60)
        pC = Fr(19, 20) if clean == 1 else Fr(1, 60)
        return {(0, 1): pA, (1, 0): pC, (1, 1): Fr(1) - pA - pC}
    out = {}
    for (a1, b1), p1 in one(l0).items():
        for (a2, b2), p2 in one(l1).items():
            out[(a1 + a2, b1 + b2)] = out.get((a1 + a2, b1 + b2), Fr(0)) + p1 * p2
    return out


# ------------------------------------------------- exact integer machinery
_COEF = {}
_HEAD = {}
_FULL = {}
_POW59 = {}


def mid_coeffs(nA, cC, K):
    """M_0..M_K, the coefficients of (19+x)^{nA} (1+59x)^{cC} (exact ints)."""
    key = (nA, cC, K)
    if key in _COEF:
        return _COEF[key]
    M = [0] * (K + 1)
    M[0] = 19 ** nA
    if K >= 1:
        num = (nA + 1121 * cC) * M[0]
        assert num % 19 == 0
        M[1] = num // 19
    for k in range(1, K):
        num = (nA + 1121 * cC - 1122 * k) * M[k] + 59 * (nA + cC - k + 1) * M[k - 1]
        dd = 19 * (k + 1)
        assert num % dd == 0
        M[k + 1] = num // dd
    _COEF[key] = M
    return M


def head_prefix(nA, cC, K, t):
    """A_k = sum_{m<=k} M_m (-1)^{tm} 59^{t(k-m)} for k = 0..K."""
    key = (nA, cC, K, t)
    if key in _HEAD:
        return _HEAD[key]
    M = mid_coeffs(nA, cC, K)
    q = 59 ** t
    A = [0] * (K + 1)
    acc = M[0]
    A[0] = acc
    sg = -1 if t % 2 else 1
    s = 1
    for k in range(1, K + 1):
        s *= sg
        acc = q * acc + s * M[k]
        A[k] = acc
    _HEAD[key] = A
    return A


def pow59(e):
    if e not in _POW59:
        _POW59[e] = 59 ** e
    return _POW59[e]


def full_num(nA, cC, t):
    """(19*59^t + (-1)^t)^{nA} (59^t + 59(-1)^t)^{cC}."""
    key = (nA, cC, t)
    if key not in _FULL:
        s = -1 if t % 2 else 1
        _FULL[key] = (19 * 59 ** t + s) ** nA * (59 ** t + 59 * s) ** cC
    return _FULL[key]


def trunc_R(nA, cC, K, t, J):
    """R with E[z_t^m 1[m > J]] = R / (59^{t(nA+cC)} 20^{nA} 60^{cC})."""
    if J < 0:
        return full_num(nA, cC, t)
    A = head_prefix(nA, cC, K, t)
    return full_num(nA, cC, t) - A[J] * pow59(t * (nA + cC - J))


class WindowMoments:
    """Exact M_x(a,b) = E_x[F_B^a F_{A^L}^b] by the binomial-convolution route."""

    def __init__(self, L, x):
        self.L = L
        self.x = x
        self.K = L // 25
        self.n = len(x)
        xx = x + x
        pref = [0]
        for v in xx:
            pref.append(pref[-1] + (1 if v == 1 else 0))
        self.groups = {}
        for r in range(self.n):
            key = (xx[r], xx[r + L - 1], pref[r + L - 1] - pref[r + 1])
            self.groups[key] = self.groups.get(key, 0) + 1

    def M(self, a, b):
        if a == 0 and b == 0:
            return Fr(1)
        L, K = self.L, self.K
        t = a + b
        q2 = 59 ** (2 * t)
        num = 0
        for (l0, l1, cC), mult in self.groups.items():
            nA = (L - 2) - cC
            inner = 0
            for (eA, eB), pep in end_table(l0, l1).items():
                if a == 0:
                    J = K - eA
                elif b == 0:
                    J = K - eB
                else:
                    J = K - min(eA, eB)
                R = trunc_R(nA, cC, K, t, J)
                W = pep * q2 * 3600 * Fr(-1, 59) ** (a * eB + b * eA)
                assert W.denominator == 1
                inner += int(W) * R
            num += mult * inner * (9 // 3 ** cC)
        return Fr(num, 9 * 3600 * 56 ** (t * L) * 20 ** (L - 2) * self.n)


def one_window_moments(L, dmax=3):
    """G_d = E[F_w | clean distance d], G2_d = E[F_w^2 | clean distance d]."""
    K = L // 25
    alpha = Fr(59, 56) ** L
    G, G2 = [], []
    A2c = Fr(19, 20) + Fr(1, 20) / 59 ** 2
    B2c = Fr(1, 60) + Fr(59, 60) / 59 ** 2
    for d in range(dmax + 1):
        nA, cC = L - d, d
        A1 = head_prefix(nA, cC, K, 1)
        head1 = Fr(A1[K], pow59(K) * 20 ** nA * 60 ** cC)
        full1 = Fr(56, 59) ** L if d == 0 else Fr(0)
        G.append(alpha * (full1 - head1))
        A2 = head_prefix(nA, cC, K, 2)
        head2 = Fr(A2[K], pow59(2 * K) * 20 ** nA * 60 ** cC)
        G2.append(alpha ** 2 * (A2c ** (L - d) * B2c ** d - head2))
    return G, G2


def profile_counts(x, w):
    """c_d(x,w) = #{starts r : Hamming(x[r..r+L-1] cyclic, w) = d}, d = 0..3,
    computed from prefix counts (w is A^L or B = C A^{L-2} C)."""
    L = len(w)
    h = len(x)
    xx = x + x
    prefC = [0]
    for v in xx:
        prefC.append(prefC[-1] + (1 if v == 1 else 0))
    c = [0, 0, 0, 0]
    for r in range(h):
        cC = prefC[r + L - 1] - prefC[r + 1]
        if w[0] == 0 and w[L - 1] == 0:          # w = A^L
            d = cC + (1 if xx[r] == 1 else 0) + (1 if xx[r + L - 1] == 1 else 0)
        else:                                    # w = B
            d = cC + (0 if xx[r] == 1 else 1) + (0 if xx[r + L - 1] == 1 else 1)
        c[d] += 1
    return c


# ---------------------------------------------------------------- main
def main():
    quick = "--quick" in sys.argv
    show = "--show" in sys.argv
    LS = [465, 20000]
    data = {}

    # ================================================================ [A]
    BLOCK[0] = "A"
    mark("A start")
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
        checkeq(len(xg) - L, L + 12, "[A] m - L = L + 12")
        data[L] = dict(K=K, H=H, M=M, eta=eta, n=n, xS=xS, xg=xg)
    eta = data[20000]["eta"]
    check(dec("6.71786e-966") <= eta <= dec("6.71787e-966"), "[A] eta_L pin at 20000")
    checkeq(data[20000]["n"], 410245525631200707804160, "[A] n_L at 20000")
    checkeq(data[465]["n"], 2976428202914880, "[A] n_L at 465")
    mark("A done")

    # ================================================================ [B]
    BLOCK[0] = "B"
    mark("B start")
    for L in [4, 7, 12]:
        for d in range(0, min(3, L) + 1):
            # exact integer coefficients at small L by plain polynomial products
            A = [1]
            for _ in range(L - d):
                B = [0] * (len(A) + 1)
                for i, v in enumerate(A):
                    B[i] += 19 * v
                    B[i + 1] += v
                A = B
            for _ in range(d):
                B = [0] * (len(A) + 1)
                for i, v in enumerate(A):
                    B[i] += v
                    B[i + 1] += 59 * v
                A = B
            checkeq(mid_coeffs(L - d, d, L), A, "[B] integer recurrence L=%d d=%d" % (L, d))
            den = 20 ** (L - d) * 60 ** d
            checkeq(sum(Fr(v, den) for v in A), Fr(1), "[B] P_d normalisation L=%d d=%d" % (L, d))
    for L in LS:
        if quick and L == 20000:
            continue
        d = data[L]
        G, G2 = one_window_moments(L)
        wmS = WindowMoments(L, d["xS"])
        wmg = WindowMoments(L, d["xg"])
        for nm, w, hs, mg, key in (
                ("A^L", [0] * L, d["H"], d["M"], (0, 1)),
                ("B", [1] + [0] * (L - 2) + [1], d["H"], d["M"], (1, 0))):
            cs = profile_counts(d["xS"], w)
            cg = profile_counts(d["xg"], w)
            checkeq(sum(cs), hs, "[B] profile S total %s L=%d" % (nm, L))
            checkeq(sum(cg), mg, "[B] profile g total %s L=%d" % (nm, L))
            muS = sum(Fr(cs[i], hs) * G[i] for i in range(4))
            muG = sum(Fr(cg[i], mg) * G[i] for i in range(4))
            e2S = sum(Fr(cs[i], hs) * G2[i] for i in range(4))
            if key == (0, 1):
                checkeq(wmS.M(0, 1), muS, "[B] mu_S(A^L) mw profile L=%d" % L)
                checkeq(wmg.M(0, 1), muG, "[B] mu_g(A^L) mw profile L=%d" % L)
                checkeq(wmS.M(0, 2), e2S, "[B] E_S[(A^L)^2] mw profile L=%d" % L)
            else:
                checkeq(wmS.M(1, 0), muS, "[B] mu_S(B) mw profile L=%d" % L)
                checkeq(wmg.M(1, 0), muG, "[B] mu_g(B) mw profile L=%d" % L)
                checkeq(wmS.M(2, 0), e2S, "[B] E_S[B^2] mw profile L=%d" % L)
    mark("B done")

    # ================================================================ [C]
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
            wm = WindowMoments(L, x)

            def f(k, alpha=alpha, K=K):
                return Fr(0) if k <= K else alpha * Fr(-1, 59) ** k

            for a in range(5):
                for b in range(5 - a):
                    if a + b == 0:
                        continue
                    bf = sum(pr * f(kB) ** a * f(kA) ** b for (kA, kB), pr in joint.items())
                    checkeq(wm.M(a, b), bf, "[C] M(%d,%d) brute force L=%d %s" % (a, b, L, nm))
    mark("C done")

    # ================================================================ [D]
    BLOCK[0] = "D"
    mark("D start (exact 2-D moments)")
    mom = {}
    for L in LS:
        if quick and L == 20000:
            continue
        d = data[L]
        wmS = WindowMoments(L, d["xS"])
        wmg = WindowMoments(L, d["xg"])
        for nm, wm in (("S", wmS), ("g", wmg)):
            for a in range(5):
                for b in range(5 - a):
                    if a + b:
                        mom[(L, nm, a, b)] = wm.M(a, b)
        mark("D: moments at L=%d available" % L)

    def sc(L, nm, a, b):
        return mom[(L, nm, a, b)] / data[L]["eta"] ** (a + b)

    def var(L, nm, a, b):
        m = sc(L, nm, a, b)
        mu = sc(L, nm, 0, 1) if a == 0 else sc(L, nm, 1, 0)
        return m - mu * mu

    def cov(L, nm):
        return sc(L, nm, 1, 1) - sc(L, nm, 0, 1) * sc(L, nm, 1, 0)

    def rho(L, nm):
        c = cov(L, nm)
        return c / (sqrt_bracket(var(L, nm, 0, 2))[1] * sqrt_bracket(var(L, nm, 2, 0))[1])

    # the note's table (Section 2)
    TABLE = {
        465: {
            "S": [("mu_B", "-0.028137166419"), ("mu_A", "-0.048534174682"),
                  ("Var_B", "0.028012500704"), ("Var_A", "0.047211698409"),
                  ("Cov", "5.92269e-5"), ("rho", "0.0016286")],
            "g": [("mu_B", "-0.028137162479"), ("mu_A", "-0.048534170743"),
                  ("Var_B", "0.028012477712"), ("Var_A", "0.047211675577"),
                  ("Cov", "-3.28764e-5"), ("rho", "-0.000904")],
        },
        20000: {
            "S": [("mu_B", "-1.508589e-12"), ("mu_A", "-2.338954e-12"),
                  ("Var_B", "1.541484e-12"), ("Var_A", "2.389831e-12"),
                  ("Cov", "6.161809e-14"), ("rho", "0.032104")],
            "g": [("mu_B", "-1.508591e-12"), ("mu_A", "-2.338957e-12"),
                  ("Var_B", "1.541486e-12"), ("Var_A", "2.389834e-12"),
                  ("Cov", "6.151343e-14"), ("rho", "0.032049")],
        },
    }
    for L in LS:
        if quick and L == 20000:
            continue
        for nm in ("S", "g"):
            for what, s in TABLE[L][nm]:
                if what == "mu_B":
                    v = sc(L, nm, 1, 0)
                elif what == "mu_A":
                    v = sc(L, nm, 0, 1)
                elif what == "Var_B":
                    v = var(L, nm, 2, 0)
                elif what == "Var_A":
                    v = var(L, nm, 0, 2)
                elif what == "Cov":
                    v = cov(L, nm)
                else:
                    v = rho(L, nm)
                pin(v, s, "[D] table %s %s L=%d" % (nm, what, L))
        mark("D: table pins L=%d done" % L)

    # ================================================================ [E]
    BLOCK[0] = "E"
    mark("E start (2-D Berry-Esseen error)")
    C1 = Fr(4748, 10000)
    SUP_PHI = Fr(2, 5)
    be = {}

    def shifted(pB, pA, i, j):
        out = {}
        for s in range(i + 1):
            for tt in range(j + 1):
                c = comb(i, s) * comb(j, tt) * (-pB) ** (i - s) * (-pA) ** (j - tt)
                out[(s, tt)] = out.get((s, tt), Fr(0)) + c
        return out

    def poly_expect(m, coef):
        tot = Fr(0)
        for (i, j), c in coef.items():
            if i == 0 and j == 0:
                tot += c
            else:
                tot += c * m[(i, j)]
        return tot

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
            e4B = poly_expect(m, shifted(mB, mA, 4, 0))
            e4A = poly_expect(m, shifted(mB, mA, 0, 4))
            e22 = poly_expect(m, shifted(mB, mA, 2, 2))
            rho4 = e4B + 2 * e22 + e4A
            # |F-mu| <= 2 eta  =>  E|X|^3 <= 2 eta E|X|^2 = 2 eta (vB+vA),
            # E|X|^4 <= (2 eta)^2 (vB+vA) but we use the exact rho4 above;
            # rho_1 = E|X_1|^3/sigma_1^3 <= 2 eta/sigma_1.
            rho3_ub = 8 * d["eta"] * (vB + vA)
            check(rho4 > 0 and rho3_ub > 0, "[E] positive absolute moments L=%d %s" % (L, nm))
            sB = sqrt_bracket(vB)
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
                              rho3_ub=rho3_ub, rho4=rho4, sB=sB[0], sA=sqrt_bracket(vA)[0])
            check(E < Fr(1, 100), "[E] E_2D < 1/100 L=%d %s" % (L, nm))
            if L == 465:
                check(E <= dec("2.08e-7"), "[E] note E_2D <= 2.08e-7 at 465 %s (%s)" % (nm, fmt(E)))
                check(E > dec("1e-7"), "[E] E_2D non-vacuous at 465 %s" % nm)
            else:
                check(E <= dec("2.39e-6"), "[E] note E_2D <= 2.39e-6 at 20000 %s (%s)" % (nm, fmt(E)))
                check(E > dec("1e-6"), "[E] E_2D non-vacuous at 20000 %s" % nm)
            if show:
                print("[E] L=%d %s E=%s t=(%s, %s, %s, %s, %s)" % (
                    L, nm, fmt(E), fmt(t1), fmt(t2), fmt(t3), fmt(t4), fmt(t5)))
    mark("E done")

    # ================================================================ [F]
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
        zT = Fr(6, 5)
        zU = Fr(11, 10) * Fr(isq + 1, isq)
        for w, vv in (("B", bg["vB"]), ("A^L", bg["vA"])):
            sd_g = sqrt_bracket(vv)[0]  # lower bracket: eps_g is then an upper bound
            eps_g = 2 * d["eta"] / (sd_g * Fr(isq))
            check(Phi_bracket(zT)[0] - eps_g >= Fr(7, 8), "[F] QT hypothesis at %s L=%d" % (w, L))
            check(Phi_bracket(zU)[1] + eps_g < Fr(7, 8), "[F] reverse BE at %s L=%d" % (w, L))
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
        check(q_lo > Fr(1198, 1000), "[F] q > 1.198 L=%d" % L)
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
        tB = bg["mB"] - zT * sqrt_bracket(bg["vB"])[1] / Fr(isq)
        tA = bg["mA"] - zT * sqrt_bracket(bg["vA"])[1] / Fr(isq)
        UB = bg["mB"] - zU * sqrt_bracket(bg["vB"])[1] / Fr(isq)
        UA = bg["mA"] - zU * sqrt_bracket(bg["vA"])[1] / Fr(isq)
        check(tB <= UB and tA <= UA, "[F] threshold order L=%d" % L)

        def zS_bracket(ell, w):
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
        # E_1 at w is C_1 rho_1(w)/sqrt(n) with rho_1(w) = E|X_w|^3/sigma_w^3
        # <= 2 eta / sigma_w (|F_w - phi_w| <= 2 eta), per coordinate.
        E1B = C1 * (2 * d["eta"] / bS["sB"]) / Fr(isq)
        E1A = C1 * (2 * d["eta"] / bS["sA"]) / Fr(isq)
        PUBh, PUAh = Phi_bracket(zUB[1]), Phi_bracket(zUA[1])
        PUBl, PUAl = Phi_bracket(zUB[0]), Phi_bracket(zUA[0])
        PtBh, PtAh = Phi_bracket(ztB[1]), Phi_bracket(ztA[1])
        PtBl, PtAl = Phi_bracket(ztB[0]), Phi_bracket(ztA[0])
        mass_lo = (1 - PUBh[1] - PUAh[1] + PUBl[0] * PUAl[0]
                   - corr - bS["E"] - E1B - E1A)
        mass_hi = (1 - PtBl[0] - PtAl[0] + PtBh[1] * PtAh[1]
                   + corr + bS["E"] + E1B + E1A)
        check(mass_lo > Fr(1, 8), "[F] joint orthant mass lower bracket > 1/8 L=%d" % L)
        check(mass_lo <= mass_hi, "[F] mass brackets ordered L=%d" % L)
        check(mass_hi <= 1 + Fr(1, 100), "[F] joint orthant mass upper bracket <= 1 L=%d" % L)
        if L == 465:
            check(excl_lo > dec("0.270"), "[F] exclusion pin at 465")
            check(mass_lo >= dec("0.2300") and mass_hi <= dec("0.2746"),
                  "[F] Theorem 4 mass pin at 465 (computed [%s,%s])" % (fmt(mass_lo), fmt(mass_hi)))
            check(mass_hi > dec("0.2745"),
                  "[F] the note's uncorrected 0.2745 upper bracket is not certified")
            check(mass_lo >= dec("0.230") and mass_hi <= dec("0.275"),
                  "[F] Result mass display at 465")
            check(dB_lo <= dec("1.2842") and dB_hi >= dec("1.2840"), "[F] d_B pin at 465")
            check(dA_lo <= dec("0.9892") and dA_hi >= dec("0.9890"), "[F] d_A pin at 465")
        else:
            check(excl_lo > dec("0.977"), "[F] exclusion pin at 20000")
            check(mass_lo >= dec("0.9717") and mass_hi <= dec("0.9932"),
                  "[F] Theorem 4 mass pin at 20000 (computed [%s,%s])" % (fmt(mass_lo), fmt(mass_hi)))
            check(mass_lo < dec("0.9718"),
                  "[F] the note's uncorrected 0.9718 lower bracket is not certified")
            check(dB_hi < 0 and dA_hi < 0, "[F] d_i < 0 at 20000")
        decisions[L] = dict(excl_lo=excl_lo, q_lo=q_lo, dB_hi=dB_hi, dA_hi=dA_hi,
                           sBg=sBg[0], sAg=sAg[0], corr=corr, mass_lo=mass_lo,
                           mass_hi=mass_hi, zUB=zUB, zUA=zUA, tB=tB, tA=tA,
                           UB=UB, UA=UA)
        if L == 465:
            pin(zUB[0], "0.184", "[F] z_S(U)_B at 465")
            pin(zUA[0], "-0.111", "[F] z_S(U)_A at 465")
        else:
            pin(zUB[0], "-2.505", "[F] z_S(U)_B at 20000")
            pin(zUA[0], "-2.229", "[F] z_S(U)_A at 20000")
        if show:
            print("[F] L=%d excl>=%s q=%s d=(%s,%s) mass=[%s,%s] zU=(%s,%s)" % (
                L, fmt(excl_lo), fmt(q_lo), fmt(dB_hi), fmt(dA_hi),
                fmt(mass_lo), fmt(mass_hi), fmt(zUB[0]), fmt(zUA[0])))
        mark("F: L=%d done" % L)

    # ================================================================ [G]
    BLOCK[0] = "G"
    mark("G start (mutations)")
    L = 465
    Sm = Fr(-1, 59)
    n_mid = L - 2
    K465 = L // 25

    # m1: K_L -> K_L - 1 changes the middle tail (P(m = K) > 0)
    A1 = head_prefix(n_mid, 0, K465, 1)
    R_lo = trunc_R(n_mid, 0, K465, 1, K465 - 1)
    R_hi = trunc_R(n_mid, 0, K465, 1, K465)
    check(R_lo != R_hi, "[G] m1 K_L -> K_L - 1 changes the middle tail")

    # m2: dropping the factor 4 in n_L
    M20 = data[20000]["M"]
    check(M20 ** 4 * (M20 + 3) != data[20000]["n"], "[G] m2 n without the 4 differs")
    checkeq(data[20000]["n"], 4 * M20 ** 4 * (M20 + 3), "[G] m2 n pin exact")

    # m3: sign flip in the alternating sum
    A_plus = head_prefix(L, 0, K465, 1)
    # rebuild the plus-sign prefix independently
    Mp = mid_coeffs(L, 0, K465)
    acc = Mp[0]
    plus = [acc]
    for k in range(1, K465 + 1):
        acc = 59 * acc + Mp[k]
        plus.append(acc)
    check(plus[K465] != A_plus[K465], "[G] m3 sign flip changes the truncated head")
    G, G2 = one_window_moments(L)
    checkeq(G[0], Fr(59, 56) ** L * (Fr(56, 59) ** L - Fr(A_plus[K465], 59 ** K465 * 20 ** L)), "[G] m3 G_0 uses minus sign")

    # m4: Cov_S -> -Cov_S killed by the table pin
    cv = cov(465, "S")
    check(cv > 0, "[G] m4 Cov_S > 0")
    check(not (dec("5.92269e-5") - unit("5.92269e-5") / 2 <= -cv
               <= dec("5.92269e-5") + unit("5.92269e-5") / 2), "[G] m4 -Cov_S outside the pin")

    # m5: wrong quantile q = 1/2 breaks the exclusion
    dd = decisions[465]
    xB_alt = Fr(1, 2) * dd["sBg"] - dd["dB_hi"]
    xA_alt = Fr(1, 2) * dd["sAg"] - dd["dA_hi"]
    alt = Phi_bracket(xB_alt)[0] * Phi_bracket(xA_alt)[0] - dd["corr"] - be[(465, "S")]["E"]
    check(alt <= Fr(1, 8), "[G] m5 q = 1/2 breaks the exclusion")
    check(dd["excl_lo"] > Fr(1, 8), "[G] m5 the true q keeps the exclusion")

    # m6: eta without the 59^{-(K+1)} exponent killed by the eta pin
    eta_alt = Fr(59, 56) ** 20000 / Fr(59) ** 800
    check(not (dec("6.71786e-966") <= eta_alt <= dec("6.71787e-966")),
          "[G] m6 eta with exponent K is outside the pin")

    # m7: statement-level - dropping the truncation indicator changes M(1,0)
    wm465 = WindowMoments(465, data[465]["xS"])
    M10_trunc = wm465.M(1, 0)
    tot = Fr(0)
    for (l0, l1, cC), mult in wm465.groups.items():
        nA = (465 - 2) - cC
        z = Fr(-1, 59)
        Em = (Fr(19, 20) + z / 20) ** nA * (Fr(1, 60) + Fr(59, 60) * z) ** cC
        Ee = Fr(0)
        for (eA, eB), pep in end_table(l0, l1).items():
            Ee += pep * z ** eB
        tot += mult * Em * Ee
    M10_untrunc = Fr(59, 56) ** 465 * tot / wm465.n
    check(M10_untrunc != M10_trunc, "[G] m7 dropping the truncation changes M(1,0)")

    # m8: statement-level - the intersection term of the mass lower bracket must
    # be ADDED (inclusion-exclusion); subtracting it gives a false bound
    dd = decisions[465]
    bS465 = be[(465, "S")]
    isq465 = isqrt(data[465]["n"])
    PUBh = Phi_bracket(dd["zUB"][1])
    PUAh = Phi_bracket(dd["zUA"][1])
    PUBl = Phi_bracket(dd["zUB"][0])
    PUAl = Phi_bracket(dd["zUA"][0])
    E1B = C1 * (2 * data[465]["eta"] / bS465["sB"]) / Fr(isq465)
    E1A = C1 * (2 * data[465]["eta"] / bS465["sA"]) / Fr(isq465)
    mass_wrong = (1 - PUBh[1] - PUAh[1] - PUBl[0] * PUAl[0]
                  - dd["corr"] - bS465["E"] - E1B - E1A)
    check(mass_wrong < Fr(1, 8), "[G] m8 subtracting the intersection term drops the mass below 1/8")
    check(dd["mass_lo"] > Fr(1, 8), "[G] m8 the true sign keeps the mass above 1/8")

    # m9: statement-level - eps = 1 instead of 10^{-30} blows the E_2D pin
    d = data[465]
    n = d["n"]
    sqn_lo = Fr(isqrt(n))
    bS465 = be[(465, "S")]
    vB, vA = bS465["vB"], bS465["vA"]
    rho3_ub = 8 * d["eta"] * (vB + vA)
    sB = sqrt_bracket(vB)
    rho1 = 2 * d["eta"] / sB[0]
    t1_big = 3 * Fr(1) * Fr(2, 5) / sB[0]
    t2 = 2 * C1 * rho1 / sqn_lo
    t3 = Fr(1, 6) * rho3_ub / sqn_lo
    t4 = Fr(5, 12) * (vB + vA) * cbrt_bracket(rho3_ub)[1] / sqn_lo
    t5 = Fr(13, 75) * bS465["rho4"] / n
    check(t1_big + t2 + t3 + t4 + t5 > dec("2.08e-7"),
          "[G] m9 eps = 1 exceeds the E_2D pin")

    # m10: statement-level - C_1 = 1/2 instead of 0.4748
    E_big = bS465["t1"] + 2 * Fr(1, 2) * rho1 / sqn_lo + t3 + t4 + t5
    check(E_big > dec("2.08e-7"), "[G] m10 C_1 = 1/2 exceeds the E_2D pin")

    # m11: statement-level - Theorem 1 displays "J = K_L - b when b > 0 and
    # J = K_L + delta when a > 0", which never subtracts e_1.  The exact rule is
    # J = max(K_L - e_1 if b > 0, K_L - e_2 if a > 0) with e_2 = e_1 + delta.
    # At a real outcome e_1 = 2, e_2 = 0 (both endpoints read C), a = b = 1:
    # the code's rule gives J = K_L - 2, the displayed one K_L - 1.
    l0, l1, cC = 0, 1, 1
    nA = 465 - 2 - cC
    check((2, 0) in end_table(l0, l1), "[G] m11 outcome (e_1,e_2) = (2,0) is possible")
    J_code = K465 - min(2, 0)
    J_note = max(K465 - 1, K465 + (0 - 2))
    check(J_note != J_code, "[G] m11 displayed J = K_L - 1 differs from the code's K_L - 2")
    check(trunc_R(nA, cC, K465, 2, K465 - 1) != trunc_R(nA, cC, K465, 2, K465 - 2),
          "[G] m11 the two J values give different tails")

    # ================================================================ report
    BLOCK[0] = "?"
    mark("done")
    if quick:
        assert BLOCK_COUNTS == {"A": 23, "B": 34, "C": 90, "D": 12, "E": 12, "F": 22, "G": 18}, BLOCK_COUNTS
    else:
        assert BLOCK_COUNTS == {"A": 23, "B": 44, "C": 90, "D": 24, "E": 24, "F": 42, "G": 18}, BLOCK_COUNTS
    print("OK (%d exact checks)" % CHECKS)
    print("block counts: " + " ".join("%s=%d" % (k, BLOCK_COUNTS[k]) for k in sorted(BLOCK_COUNTS)))


if __name__ == "__main__":
    main()
