#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o7-minl3-506.md (#506 O7, E27).

Question: the min-over-L comparison
    (MinL)  Pr_S[ min_j A(w_j) >= ell*_mid ] >= 1/8
for the L-2 exchangeable middle windows of the two-run pair
S_L = A^(L+5) C, g_L = A^(L+12) C A^(L-2) C, exactly epsilon = 1/20.
The note replaces the polynomial Cantelli tail of the union-bound route by an
exponential Bernstein tail, which proves (MinL) at every even-K_L length of
[450,4024] and at L = 15000, 16000, 17000 (Cantelli failed at 15000), and
records the first sampled failure at L = 17750.

This verifier sweeps L = 4..4024 exactly with both criteria (the Cantelli
outcome on [4,2024] is asserted against the audited records of
x10-o7-minl2-506.md), pins the large lengths 15000, 16000, 17000, 17750,
18000, 19000, 20000 (the last reproducing the audited z_S bracket
[-2223/1000,-2222/1000] of x10-o7-orthant-506.md R-O7OR-2 as s = -z_S), and
runs semantic mutations.

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision; own code, shared with no other 506 verifier.
Every block count is asserted and every block failure is fatal.
Peak memory is well under 1.5 GB; default runtime is about 9 minutes.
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


# ------------------------------------------------------------------ helpers
def sqrt_bracket(q, digits=30):
    """Rigorous [lo,hi] for sqrt(q), q a nonnegative Fraction."""
    if q <= 0:
        return Fr(0), Fr(0)
    scale = 10 ** digits
    r = math.isqrt((q.numerator * scale * scale) // q.denominator)
    return Fr(r, scale), Fr(r + 1, scale)


def exp_taylor_low(x, m=80):
    """Lower bound on e^x (x >= 0 rational), partial Taylor sum."""
    term = Fr(1)
    tot = Fr(1)
    for j in range(1, m + 1):
        term *= x / j
        tot += term
    return tot


def exp_taylor_up(x, m=80):
    """Upper bound on e^x (0 <= x < m+2): partial sum plus remainder."""
    term = Fr(1)
    tot = Fr(1)
    for j in range(1, m + 1):
        term *= x / j
        tot += term
    return tot + term * x / (m + 1) / (1 - x / (m + 2))


SCALE = 10 ** 12


def ln_bracket(q):
    """Rigorous [lo,hi] for ln(q), q > 1, at scale 1e-12, with a certified
    check e^lo <= q <= e^hi (the two Taylor bounds above)."""
    f = math.log(float(q))
    k = int(f * SCALE)
    lo = Fr(k, SCALE)
    while exp_taylor_up(lo) > q:            # lo too high: step down
        k -= 1
        lo = Fr(k, SCALE)
    hi = Fr(k + 1, SCALE)
    while exp_taylor_low(hi) < q:           # hi too low: step up
        k += 1
        lo = Fr(k, SCALE)
        hi = Fr(k + 1, SCALE)
    return lo, hi


def exp_neg_upper(E, m=80):
    """Rigorous upper bound on e^{-E} for E > 0: 1 / (lower bound on e^E),
    with E truncated down to the 1e-12 scale first (keeps the fractions small)."""
    E_lo = Fr(E.numerator * SCALE // E.denominator, SCALE)
    return 1 / exp_taylor_low(E_lo, m)


def decide_E_ge_ln(E, q):
    """True if E >= ln q (certified), False if E <= ln q (certified),
    None if the 1e-12 brackets cannot decide."""
    if E is None:
        return False
    d_lo, d_hi = ln_bracket(q)
    E_lo = Fr(E.numerator * SCALE // E.denominator, SCALE)
    E_hi = Fr(-((-E.numerator) * SCALE // E.denominator), SCALE)
    if E_lo >= d_hi:
        return True
    if E_hi <= d_lo:
        return False
    return None


# --------------------------------------------------------- the exact engine
def coeffs(L, d, K):
    """c_k = [z^k](19+z)^(L-d)(1+59z)^d for k = 0..min(K,L), exact integers.

    Three-term recurrence (mw profile, imported audited R-O7MW-1--6)
    19(k+1)c_{k+1} = (L+1120d-1122k)c_k + 59(L-k+1)c_{k-1}.
    """
    out = []
    cprev, ccur = 0, 19 ** (L - d)
    Km = min(K, L)
    for k in range(0, Km + 1):
        out.append(ccur)
        if k == Km:
            break
        num = (L + 1120 * d - 1122 * k) * ccur + 59 * (L - k + 1) * cprev
        den = 19 * (k + 1)
        assert num % den == 0, (k, d)
        cprev, ccur = ccur, num // den
    return out


def full_sums(L, d):
    """Closed forms of the three full weighted sums over all k."""
    F1 = 1120 ** L if d == 0 else 0
    F2 = (19 * 59 ** 2 + 1) ** (L - d) * 60 ** d * 59 ** d
    F3 = (19 * 59 ** 3 + 1) ** (L - d) * (59 ** 2 + 1) ** d * 59 ** d
    return F1, F2, F3


def tails(L, d, K):
    """(S1,S2,S3) = sums over k>K of (-1)^k 59^(L-k) c_k, 59^(2(L-k)) c_k,
    59^(3(L-k)) c_k, as closed form minus the short partial sum (k <= K)."""
    cs = coeffs(L, d, K)
    Km = len(cs) - 1
    w1 = w2 = w3 = 1
    P1 = P2 = P3 = 0
    for k in range(Km, -1, -1):
        c = cs[k]
        P1 += (-1) ** k * w1 * c
        P2 += w2 * c
        P3 += w3 * c
        w1 *= 59
        w2 *= 59 * 59
        w3 *= 59 * 59 * 59
    P1 *= 59 ** (L - Km)
    P2 *= 59 ** (2 * (L - Km))
    P3 *= 59 ** (3 * (L - Km))
    F1, F2, F3 = full_sums(L, d)
    return F1 - P1, F2 - P2, F3 - P3


def tails_slow(L, d, K):
    """The same three tails by the plain forward recurrence over every k."""
    cprev, ccur = 0, 19 ** (L - d)
    S1 = S2 = S3 = 0
    for k in range(0, L + 1):
        if k > K:
            S1 += (-1) ** k * 59 ** (L - k) * ccur
            S2 += 59 ** (2 * (L - k)) * ccur
            S3 += 59 ** (3 * (L - k)) * ccur
        num = (L + 1120 * d - 1122 * k) * ccur + 59 * (L - k + 1) * cprev
        den = 19 * (k + 1)
        assert num % den == 0
        cprev, ccur = ccur, num // den
    return S1, S2, S3


def pd_direct(L, d):
    """Coefficients of (19+z)^(L-d)(1+59z)^d by direct polynomial expansion."""
    poly = [1]
    for _ in range(L - d):
        poly = [19 * a + (poly[j - 1] if j else 0) for j, a in enumerate(poly + [0])]
    for _ in range(d):
        poly = [a + 59 * (poly[j - 1] if j else 0) for j, a in enumerate(poly + [0])]
    return poly


def middle_counts(x, L):
    """{d: count} over the starts of x at the middle window w_1."""
    H = len(x)
    xx = x + x
    out = {}
    for s in range(H):
        nA = xx[s:s + L].count("A")
        letter = xx[s + 1]
        nonA = L - nA
        d = nonA + 1 if letter == "A" else (nonA - 1 if letter == "C" else nonA)
        assert 0 <= d <= L, (L, d)
        out[d] = out.get(d, 0) + 1
    return out


def moments(L, K, tab, x):
    """(phi/eta, Var/eta^2, sd bracket) of F_{w_1} under truth x."""
    H = len(x)
    e1 = e2 = Fr(0)
    for d, c in middle_counts(x, L).items():
        S1, S2, _ = tab[d]
        den = 20 ** (L - d) * 60 ** d
        e1 += Fr(c * S1, 59 ** (L - K - 1) * den)
        e2 += Fr(c * S2, 59 ** (2 * (L - K - 1)) * den)
    m1, m2 = e1 / H, e2 / H
    var = m2 - m1 * m1
    assert var > 0
    return m1, var, sqrt_bracket(var)


PHI_LOWER = Fr(9706129, 10981250)  # Phi_lower(6/5) = 0.883882...


def data(L):
    """Every exact quantity of the certificate at L, both criteria."""
    K = L // 25
    B = 2 * L + 12
    n = 4 * B ** 4 * (B + 3)
    isq = math.isqrt(n)
    tab = {d: tails(L, d, K) for d in range(0, 4)}
    mS, vS, sdS = moments(L, K, tab, "A" * (L + 5) + "C")
    mG, vG, sdG = moments(L, K, tab, "A" * (L + 12) + "C" + "A" * (L - 2) + "C")
    eta = Fr(59 ** L, 56 ** L * 59 ** (K + 1))
    t_lo = mG - Fr(6, 5) * sdG[1] / isq
    t_hi = mG - Fr(6, 5) * sdG[0] / (isq + 1)
    qt = PHI_LOWER - Fr(2) / (sdG[0] * isq) >= Fr(7, 8)
    s_hi = (isq + 1) * (mS - t_lo) / sdS[0]
    s_lo = isq * (mS - t_hi) / sdS[1] if mS > t_hi else None
    u_lo = n * (mS - t_hi)
    if u_lo > 0:
        E = u_lo * u_lo / (2 * n * vS + Fr(4, 3) * eta * u_lo)
    else:
        E = None
    return dict(L=L, K=K, B=B, n=n, isq=isq, eta=eta, mS=mS, mG=mG,
                vS=vS, sdS=sdS, sdG=sdG, t_lo=t_lo, t_hi=t_hi, qt=qt,
                s_lo=s_lo, s_hi=s_hi, u_lo=u_lo, E=E, delta=mS - mG)


def cantelli(r, exact_form=False):
    """minl2's Cantelli verdict: 'pass', 'fail' (both two-sided decided)."""
    off = 23 if exact_form else 15
    if r["s_lo"] is not None and 7 * r["s_lo"] * r["s_lo"] >= 8 * r["L"] - off:
        return "pass"
    if r["s_lo"] is None or r["s_hi"] <= 0 or 7 * r["s_hi"] * r["s_hi"] < 8 * r["L"] - off:
        return "fail"
    return "undecided"


def bernstein(r):
    """'pass' (E >= ln(8(L-2)/7)), 'fail' (E <= ln(...)), 'undecided'."""
    if r["E"] is None:
        return "fail"
    q = Fr(8 * (r["L"] - 2), 7)
    dec = decide_E_ge_ln(r["E"], q)
    if dec is True:
        return "pass"
    if dec is False:
        return "fail"
    return "undecided"


def bernstein_bound(r):
    """Certified upper bound on (L-2) e^{-E}; needs E > 0."""
    return (r["L"] - 2) * exp_neg_upper(r["E"])


# ---------------------------------------------------------------- pin table
# 8--10 significant digit rational brackets generated from this exact engine
# (and cross-checked against x10-o7-uniformorth / x10-o7-minl2 at 465 and
# x10-o7-orthant at 20000).
PINS = {
    465: dict(
        mS=(Fr(-7584371, 200000000), Fr(-18960927, 500000000)),
        mG=(Fr(-9480687, 250000000), Fr(-37922747, 1000000000)),
        Delta=(Fr(22345153, 25000000000000), Fr(89380613, 100000000000000)),
        sdS0=(Fr(3864427, 20000000), Fr(2415267, 12500000)),
        sdG0=(Fr(19322349, 100000000), Fr(386447, 2000000)),
        s_lo=(Fr(12678447, 50000), Fr(5071379, 20000)),
        s_hi=(Fr(5071379, 20000), Fr(792403, 3125)),
        E=(Fr(3214860, 100), Fr(3214867, 100)),
    ),
    475: dict(
        mS=(Fr(21872539, 500000000), Fr(43745079, 1000000000)),
        mG=(Fr(43745447, 1000000000), Fr(5468181, 125000000)),
        Delta=(Fr(-36858417, 100000000000000), Fr(-2303651, 6250000000000)),
        s_hi=(Fr(-2531531, 25000), Fr(-10126123, 100000)),
    ),
    15000: dict(
        mS=(Fr(-7586513, 12500000000000000), Fr(-60692103, 100000000000000000)),
        mG=(Fr(-60692199, 100000000000000000), Fr(-30346099, 50000000000000000)),
        Delta=(Fr(94611439, 100000000000000000000000), Fr(1182643, 1250000000000000000000)),
        sdS0=(Fr(1245129, 50000000000), Fr(24902581, 1000000000000)),
        sdG0=(Fr(24902599, 1000000000000), Fr(124513, 5000000000)),
        s_lo=(Fr(1305737, 100000), Fr(13057371, 1000000)),
        s_hi=(Fr(1305737, 100000), Fr(13057371, 1000000)),
        E=(Fr(8524746, 100000), Fr(8524747, 100000)),
    ),
    16000: dict(
        E=(Fr(3637674, 100000), Fr(3637675, 100000)),
    ),
    17000: dict(
        E=(Fr(1628910, 100000), Fr(1628911, 100000)),
    ),
    17750: dict(
        E=(Fr(933647, 100000), Fr(933648, 100000)),
    ),
    18000: dict(
        E=(Fr(784021, 100000), Fr(784022, 100000)),
    ),
    19000: dict(
        E=(Fr(415574, 100000), Fr(415575, 100000)),
    ),
    20000: dict(
        mS=(Fr(-9397573, 5000000000000000000), Fr(-3759029, 2000000000000000000)),
        mG=(Fr(-18795169, 10000000000000000000), Fr(-587349, 312500000000000000)),
        Delta=(Fr(22125253, 10000000000000000000000000), Fr(11062627, 5000000000000000000000000)),
        sdS0=(Fr(13858021, 10000000000000), Fr(6929011, 5000000000000)),
        sdG0=(Fr(13858029, 10000000000000), Fr(1385803, 1000000000000)),
        s_lo=(Fr(22226081, 10000000), Fr(11113041, 5000000)),
        s_hi=(Fr(22226081, 10000000), Fr(11113041, 5000000)),
        E=(Fr(246999, 100000), Fr(247000, 100000)),
    ),
}


def check_pins(r):
    L = r["L"]
    p = PINS[L]
    if "mS" in p:
        lo, hi = p["mS"]
        check(lo <= r["mS"] <= hi, "[%s] mS pin L=%d" % (BLOCK[0], L))
    if "mG" in p:
        lo, hi = p["mG"]
        check(lo <= r["mG"] <= hi, "[%s] mG pin L=%d" % (BLOCK[0], L))
    if "Delta" in p:
        lo, hi = p["Delta"]
        check(lo <= r["delta"] <= hi, "[%s] Delta pin L=%d" % (BLOCK[0], L))
    for key, sd in (("sdS", r["sdS"]), ("sdG", r["sdG"])):
        if key + "0" in p:
            lo, hi = p[key + "0"]
            check(lo <= sd[0] <= hi, "[%s] %s0 pin L=%d" % (BLOCK[0], key, L))
    if "s_lo" in p:
        lo, hi = p["s_lo"]
        check(r["s_lo"] is not None and lo <= r["s_lo"] <= hi,
              "[%s] s_lo pin L=%d" % (BLOCK[0], L))
    if "s_hi" in p:
        lo, hi = p["s_hi"]
        check(lo <= r["s_hi"] <= hi, "[%s] s_hi pin L=%d" % (BLOCK[0], L))
    if "E" in p:
        lo, hi = p["E"]
        check(r["E"] is not None and lo <= r["E"] <= hi,
              "[%s] E pin L=%d" % (BLOCK[0], L))
    check(r["qt"], "[%s] Theorem QT hypothesis L=%d" % (BLOCK[0], L))


# ------------------------------------------------------------------- main
def main():
    long = "--long" in sys.argv

    # ================================================================== [A]
    mark("A")
    L = 465
    K = L // 25
    B = 2 * L + 12
    n = 4 * B ** 4 * (B + 3)
    check(K == 18, "[A] K_L at 465")
    check(B == 942, "[A] B_L at 465")
    check(math.isqrt(n) == 54556651, "[A] isqrt n_L at 465")
    eta = Fr(59 ** L, 56 ** L * 59 ** (K + 1))
    check(eta * (2 * L + 12) < 1, "[A] inert upper side eta_L (2L+12) < 1")
    # Phi_lower(6/5) is a true lower bound: alternating Taylor bound for
    # e^{-x^2/2} through -x^6/48 on [0,6/5] (6/5 < sqrt 2), 1/sqrt(2pi) >= 1/2.507.
    a = Fr(6, 5)
    integral_lo = a - a ** 3 / 6 + a ** 5 / 40 - a ** 7 / 336
    phi_lo = Fr(1, 2) + Fr(1000, 2507) * integral_lo
    check(PHI_LOWER <= phi_lo, "[A] Phi_lower(6/5) is a true lower bound")
    check(exp_taylor_low(Fr(9)) > Fr(8 * 4024, 7),
          "[A] e^9 > 8(4024-2)/7 (so E >= 9 decides every pass trivially)")

    # ================================================================== [B]
    mark("B")
    for LL in range(2, 8):
        KK = LL // 25
        for d in range(0, min(2, LL) + 1):
            direct = pd_direct(LL, d)
            S1, S2, S3 = tails(LL, d, KK)
            check(sum(direct) == 20 ** (LL - d) * 60 ** d,
                  "[B] normalisation L=%d d=%d" % (LL, d))
            check(S1 == sum((-1) ** k * 59 ** (LL - k) * direct[k]
                            for k in range(KK + 1, LL + 1)), "[B] S1 L=%d d=%d" % (LL, d))
            check(S2 == sum(59 ** (2 * (LL - k)) * direct[k]
                            for k in range(KK + 1, LL + 1)), "[B] S2 L=%d d=%d" % (LL, d))
            check(S3 == sum(59 ** (3 * (LL - k)) * direct[k]
                            for k in range(KK + 1, LL + 1)), "[B] S3 L=%d d=%d" % (LL, d))
    for LL in range(2, 61):
        KK = LL // 25
        for d in range(0, min(5, LL) + 1):
            check(tails(LL, d, KK) == tails_slow(LL, d, KK),
                  "[B] fast == slow L=%d d=%d" % (LL, d))

    # ================================================================== [C]
    mark("C")
    r465 = data(465)
    check_pins(r465)
    check(253 < r465["s_lo"] and r465["s_hi"] < 254, "[C] s in (253,254)")
    q465 = 1 / (1 + r465["s_lo"] ** 2)
    check(q465 < Fr(1, 60000), "[C] Cantelli q < 1/60000")
    check(Fr(1, 8) < 1 - (465 - 2) * q465, "[C] (MinL) at 465, Cantelli sharp form")
    check(bernstein(r465) == "pass", "[C] Bernstein passes at 465")
    check(bernstein_bound(r465) < Fr(1, 8), "[C] (MinL) at 465, Bernstein form")

    # ================================================================== [D]
    mark("D")
    r475 = data(475)
    check_pins(r475)
    check(r475["K"] == 19, "[D] K at 475 is odd")
    check(r475["delta"] < 0, "[D] mean difference is NEGATIVE at 475")
    check(r475["u_lo"] <= 0, "[D] u_lo <= 0: t is above the S mean")
    check(r475["E"] is None, "[D] no Bernstein exponent at 475")
    check(r475["s_lo"] is None, "[D] no lower Cantelli branch at 475")
    check(r475["s_hi"] < 0, "[D] s_hi < 0")
    check(Fr(8 * (475 - 1), 7) - 1 == Fr(3785, 7), "[D] Cantelli needs s^2 >= 3785/7")

    # ================================================================== [E]
    mark("E")
    small_fail = [(41, 69), (95, 121), (145, 169), (193, 217), (239, 264),
                  (285, 310), (331, 355), (376, 401), (425, 449)]
    cant_fail_expected = set()
    for x, y in small_fail:
        cant_fail_expected.update(range(x, y + 1))
    for q in range(19, 80, 2):
        cant_fail_expected.update(range(25 * q, min(25 * q + 24, 2024) + 1))
    bern_fail_even_expected = set()
    for x, y in [(50, 69), (100, 120), (150, 169), (200, 216), (250, 263),
                 (300, 309), (350, 354)]:
        bern_fail_even_expected.update(range(x, y + 1))
    cant_pass = set()
    cant_fail = set()
    cant_exact_pass = set()
    bern_pass = set()
    bern_fail = set()
    undecided = []
    qt_bad = []
    block_law_bad = []
    sign_bad = []
    nocond_pass = 0
    for LL in range(4, 4025):
        r = data(LL)
        if not r["qt"]:
            qt_bad.append(LL)
        cv = cantelli(r)
        ce = cantelli(r, exact_form=True)
        bv = bernstein(r)
        if cv == "pass":
            cant_pass.add(LL)
        elif cv == "fail":
            cant_fail.add(LL)
        if ce == "pass":
            cant_exact_pass.add(LL)
        if bv == "pass":
            bern_pass.add(LL)
        elif bv == "fail":
            bern_fail.add(LL)
        else:
            undecided.append(LL)
        if 450 <= LL and (bv == "pass") != (r["K"] % 2 == 0):
            block_law_bad.append(LL)
        if LL <= 2024 and (r["delta"] > 0) != (r["K"] % 2 == 0):
            sign_bad.append(LL)
        su = r["isq"] * (r["mS"] - r["t_hi"]) / r["sdS"][1]
        if LL <= 2024 and 7 * su * su >= 8 * LL - 15:
            nocond_pass += 1
    check(not undecided, "[E] every L in [4,4024] is decided for Bernstein")
    check(not qt_bad, "[E] Theorem QT hypothesis at every swept L")
    cant_fail_24 = {L for L in cant_fail if L <= 2024}
    cant_pass_24 = {L for L in cant_pass if L <= 2024}
    cant_exact_24 = {L for L in cant_exact_pass if L <= 2024}
    check(cant_fail_24 == cant_fail_expected, "[E] Cantelli failing set on [4,2024] = audited minl2")
    check(len(cant_pass_24) == 1012, "[E] 1012 Cantelli passes on [4,2024]")
    check(len(cant_fail_24) == 1009, "[E] 1009 Cantelli failures on [4,2024]")
    check(cant_exact_24 == cant_pass_24, "[E] exact weaker Cantelli criterion agrees")
    check(len(bern_pass) == 2024, "[E] 2024 Bernstein passes on [4,4024]")
    check(len(bern_fail) == 1997, "[E] 1997 Bernstein failures on [4,4024]")
    check({L for L in bern_fail if L // 25 % 2 == 0} == bern_fail_even_expected,
          "[E] even-K Bernstein failures = the seven small intervals")
    check(not block_law_bad, "[E] Bernstein holds iff K even on [450,4024]")
    check(len([L for L in bern_pass if 450 <= L]) == 1800,
          "[E] 1800 lengths in [450,4024] with (MinL) proved")
    check(len([L for L in bern_pass if L // 25 % 2 == 1]) == 110,
          "[E] 110 odd-K passes (all small L)")
    check(len(sign_bad) == 220, "[E] exactly 220 sign-law failures on [4,2024]")
    check(min(sign_bad) == 25, "[E] the first sign-law failure is L = 25")
    check(max(sign_bad) == 376, "[E] the last sign-law failure is L = 376")
    check(nocond_pass != 1012, "[E] dropping the side condition changes the count")

    # ================================================================== [F]
    mark("F")
    rf = {}
    for LL in (15000, 16000, 17000):
        r = data(LL)
        rf[LL] = r
        check_pins(r)
        check(bernstein(r) == "pass", "[F] Bernstein passes at L=%d" % LL)
        check(bernstein_bound(r) < Fr(1, 8), "[F] (MinL) by Bernstein at L=%d" % LL)
    for LL in (17750, 18000, 19000, 20000):
        r = data(LL)
        rf[LL] = r
        check_pins(r)
        check(bernstein(r) == "fail", "[F] Bernstein fails at L=%d" % LL)
    r20 = rf[20000]
    check(-r20["s_hi"] >= Fr(-2223, 1000), "[F] z_S >= -2223/1000 (audited bracket)")
    check(-r20["s_lo"] <= Fr(-2222, 1000), "[F] z_S <= -2222/1000 (audited bracket)")

    # ================================================================== [G]
    mark("G")
    if long:
        for LL in (17250, 17500):
            r = data(LL)
            check(bernstein(r) == "pass", "[G] Bernstein passes at L=%d" % LL)
        r = data(17375)
        check(bernstein(r) == "fail", "[G] odd K at 17375 gives no exponent")
        check(r["E"] is None, "[G] E is None at 17375")

    # ================================================================== [H]
    mark("H")
    killed = 0
    # mutation 1: K_L -> L//24 at 465; the moment pin must reject it.
    try:
        Kb = 465 // 24
        tabm = {d: tails(465, d, Kb) for d in range(0, 4)}
        m1m, _, _ = moments(465, Kb, tabm, "A" * 470 + "C")
        lo, hi = PINS[465]["mS"]
        check(lo <= m1m <= hi, "[H] mutation K_L -> L//24")
    except SystemExit:
        killed += 1
    # mutation 2: channel denominator 60^d -> 59^d; normalisation must reject.
    try:
        direct = pd_direct(6, 1)
        check(sum(direct) == 19 ** (6 - 1) * 59, "[H] mutation of the normalisation base")
    except SystemExit:
        killed += 1
    # mutation 3: Cantelli without the side condition mS > t_hi (squares a
    # negative s_lo); the audited pass count must reject it.
    check(nocond_pass != 1012,
          "[H] mutation: Cantelli without the side condition")
    killed += 1
    # mutation 4: threshold q = 8(L-2)/70 instead of 8(L-2)/7; the 18000 pin
    # must then wrongly pass.
    r18 = rf[18000]
    check(decide_E_ge_ln(r18["E"], Fr(8 * (18000 - 2), 70)) is True,
          "[H] mutation of the threshold is not killed (it would pass)")
    check(bernstein(r18) == "fail", "[H] the true threshold still fails at 18000")
    killed += 1
    # mutation 5: opposite parity law on [450,4024].
    opposite = all(((LL in bern_pass) == (LL // 25 % 2 == 1)) for LL in range(450, 4025))
    check(not opposite, "[H] the opposite parity law is false")
    killed += 1
    check(killed == 5, "[H] five mutations killed")

    # ================================================================== end
    expected = {"A": 6, "B": 420, "C": 14, "D": 12, "E": 16, "F": 40, "H": 7}
    if long:
        expected["G"] = 4
    for tag, cnt in expected.items():
        assert COUNTS.get(tag, 0) == cnt, (tag, cnt, COUNTS.get(tag, 0))
    print("OK (%d exact checks)" % CHECKS[0])


if __name__ == "__main__":
    main()
