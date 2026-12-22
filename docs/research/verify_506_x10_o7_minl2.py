#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o7-minl2-506.md (#506 O7, E27).

Question: the min-over-L comparison
    (MinL)  Pr_S[ min_j A(w_j) >= ell*_mid ] >= 1/8
for the L-2 exchangeable middle windows of the two-run pair
S_L = A^(L+5) C, g_L = A^(L+12) C A^(L-2) C, beyond L = 465, exactly
epsilon = 1/20.  The note proves (MinL) by the Cantelli/union-bound
certificate at every L of a large exact range and gives the exact obstruction
at the first failing L: the mean difference changes sign with the parity of
K_L = floor(L/25).

This verifier sweeps L = 4..2024 exactly (default; every L two-sided decided),
pins the audited values at L = 465 (s in (253,254), reproducing
x10-o7-uniformorth-506.md R-O7UO-1--7) and the obstruction at L = 475, and
pins L = 500, 1000, 5000, 10000.  --long adds L = 15000 and L = 20000 (the
latter reproducing the audited z_S bracket [-2223/1000,-2222/1000] of
x10-o7-orthant-506.md R-O7OR-2 as s = -z_S).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision; own code, shared with no other 506 verifier.
Every block count is asserted and every block failure is fatal.
Peak memory is a few hundred MB at most; default runtime about two minutes.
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


# --------------------------------------------------------- the exact engine
def coeffs(L, d, K):
    """c_k = [z^k](19+z)^(L-d)(1+59z)^d for k = 0..min(K,L), exact integers.

    Three-term recurrence 19(k+1)c_{k+1} = (L+1120d-1122k)c_k
    + 59(L-k+1)c_{k-1} (the mw profile recurrence, imported audited
    R-O7MW-1--6), with small multipliers only.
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
    """Closed forms of sum_k (-1)^k 59^(L-k)c_k, sum_k 59^(2(L-k))c_k,
    sum_k 59^(3(L-k))c_k over all k."""
    F1 = 1120 ** L if d == 0 else 0
    F2 = (19 * 59 ** 2 + 1) ** (L - d) * 60 ** d * 59 ** d
    F3 = (19 * 59 ** 3 + 1) ** (L - d) * (59 ** 2 + 1) ** d * 59 ** d
    return F1, F2, F3


def tails(L, d, K):
    """(S1,S2,S3) = sums over k>K of (-1)^k 59^(L-k)c_k, 59^(2(L-k))c_k,
    59^(3(L-k))c_k, as closed form minus the short partial sum (k<=K)."""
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
    """Same three tails by the plain forward recurrence over every k."""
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
    """{d: count} over the h starts of x, at the middle window w_1."""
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


def certificate(L):
    """All exact data of the Cantelli/union-bound certificate at L."""
    K = L // 25
    B = 2 * L + 12
    n = 4 * B ** 4 * (B + 3)
    isq = math.isqrt(n)
    tab = {d: tails(L, d, K) for d in range(0, 4)}
    mS, vS, sdS = moments(L, K, tab, "A" * (L + 5) + "C")
    mG, vG, sdG = moments(L, K, tab, "A" * (L + 12) + "C" + "A" * (L - 2) + "C")
    # t = phi_g - (6/5) sd_g/sqrt(n);  t_lo <= t <= t_hi
    t_lo = mG - Fr(6, 5) * sdG[1] / isq
    t_hi = mG - Fr(6, 5) * sdG[0] / (isq + 1)
    # Theorem QT hypothesis: Phi(6/5) - rho_g/(sigma_g^3 sqrt n) >= 7/8,
    # with rho_g <= 2 eta_L Var_g (|F| <= eta_L).
    qt = PHI_LOWER - Fr(2) / (sdG[0] * isq) >= Fr(7, 8)
    s_lo = isq * (mS - t_hi) / sdS[1] if mS > t_hi else None
    s_hi = (isq + 1) * (mS - t_lo) / sdS[0]
    return dict(L=L, K=K, isq=isq, mS=mS, mG=mG, sdS=sdS, sdG=sdG,
                t_lo=t_lo, t_hi=t_hi, s_lo=s_lo, s_hi=s_hi, qt=qt)


PHI_LOWER = Fr(9706129, 10981250)  # Phi_lower(6/5) = 0.883882...


def verdict(r):
    """'pass' (certificate gives (MinL)), 'fail' (certificate refuted), or
    'undecided' (the brackets do not decide the route)."""
    L = r["L"]
    if r["s_lo"] is not None and 7 * r["s_lo"] * r["s_lo"] >= 8 * L - 15:
        return "pass"
    if r["s_lo"] is None or r["s_hi"] <= 0 or 7 * r["s_hi"] * r["s_hi"] < 8 * L - 15:
        return "fail"
    return "undecided"


# ---------------------------------------------------------------- pin table
# 8-significant-digit rational brackets, generated from the exact engine.
PINS = {
    465: dict(
        mS=(Fr(-7584371, 200000000), Fr(-18960927, 500000000)),
        mG=(Fr(-9480687, 250000000), Fr(-37922747, 1000000000)),
        Delta=(Fr(22345153, 25000000000000), Fr(89380613, 100000000000000)),
        sdS0=(Fr(3864427, 20000000), Fr(2415267, 12500000)),
        sdS1=(Fr(3864427, 20000000), Fr(2415267, 12500000)),
        sdG0=(Fr(19322349, 100000000), Fr(386447, 2000000)),
        sdG1=(Fr(19322349, 100000000), Fr(386447, 2000000)),
        s_lo=(Fr(12678447, 50000), Fr(5071379, 20000)),
        s_hi=(Fr(5071379, 20000), Fr(792403, 3125)),
    ),
    475: dict(
        mS=(Fr(21872539, 500000000), Fr(43745079, 1000000000)),
        mG=(Fr(43745447, 1000000000), Fr(5468181, 125000000)),
        Delta=(Fr(-36858417, 100000000000000), Fr(-2303651, 6250000000000)),
        sdS0=(Fr(5170837, 25000000), Fr(20683349, 100000000)),
        sdS1=(Fr(5170837, 25000000), Fr(20683349, 100000000)),
        sdG0=(Fr(20683427, 100000000), Fr(5170857, 25000000)),
        sdG1=(Fr(20683427, 100000000), Fr(5170857, 25000000)),
        s_hi=(Fr(-2531531, 25000), Fr(-10126123, 100000)),
    ),
    500: dict(
        mS=(Fr(-2590639, 62500000), Fr(-41450223, 1000000000)),
        mG=(Fr(-20725319, 500000000), Fr(-41450637, 1000000000)),
        Delta=(Fr(41379287, 100000000000000), Fr(5172411, 12500000000000)),
        sdS0=(Fr(10078593, 50000000), Fr(20157187, 100000000)),
        sdS1=(Fr(10078593, 50000000), Fr(20157187, 100000000)),
        sdG0=(Fr(10078639, 50000000), Fr(20157279, 100000000)),
        sdG1=(Fr(10078639, 50000000), Fr(20157279, 100000000)),
        s_lo=(Fr(6758031, 50000), Fr(13516063, 100000)),
        s_hi=(Fr(6758031, 50000), Fr(13516063, 100000)),
    ),
    1000: dict(
        mS=(Fr(-521051, 31250000), Fr(-16673631, 1000000000)),
        mG=(Fr(-16673873, 1000000000), Fr(-1042117, 62500000)),
        Delta=(Fr(24094507, 100000000000000), Fr(6023627, 25000000000000)),
        sdS0=(Fr(12945313, 100000000), Fr(6472657, 50000000)),
        sdS1=(Fr(12945313, 100000000), Fr(6472657, 50000000)),
        sdG0=(Fr(3236351, 25000000), Fr(2589081, 20000000)),
        sdG1=(Fr(3236351, 25000000), Fr(2589081, 20000000)),
        s_lo=(Fr(67763951, 100000), Fr(4235247, 6250)),
        s_hi=(Fr(67763951, 100000), Fr(4235247, 6250)),
    ),
    5000: dict(
        mS=(Fr(-82217763, 1000000000000), Fr(-41108881, 500000000000)),
        mG=(Fr(-82218127, 1000000000000), Fr(-41109063, 500000000000)),
        Delta=(Fr(9085371, 25000000000000000), Fr(7268297, 20000000000000000)),
        sdS0=(Fr(91652133, 10000000000), Fr(45826067, 5000000000)),
        sdS1=(Fr(91652133, 10000000000), Fr(45826067, 5000000000)),
        sdG0=(Fr(18330467, 2000000000), Fr(5728271, 625000000)),
        sdG1=(Fr(18330467, 2000000000), Fr(5728271, 625000000)),
        s_lo=(Fr(127477, 160), Fr(39836563, 50000)),
        s_hi=(Fr(127477, 160), Fr(39836563, 50000)),
    ),
    10000: dict(
        mS=(Fr(-1039373, 5000000000000), Fr(-20787459, 100000000000000)),
        mG=(Fr(-5196877, 25000000000000), Fr(-20787507, 100000000000000)),
        Delta=(Fr(47940741, 100000000000000000000), Fr(23970371, 50000000000000000000)),
        sdS0=(Fr(46087023, 100000000000), Fr(2880439, 6250000000)),
        sdS1=(Fr(46087023, 100000000000), Fr(2880439, 6250000000)),
        sdG0=(Fr(11521769, 25000000000), Fr(46087077, 100000000000)),
        sdG1=(Fr(11521769, 25000000000), Fr(46087077, 100000000000)),
        s_lo=(Fr(5953657, 50000), Fr(2381463, 20000)),
        s_hi=(Fr(5953657, 50000), Fr(2381463, 20000)),
    ),
    15000: dict(
        mS=(Fr(-7586513, 12500000000000000), Fr(-60692103, 100000000000000000)),
        mG=(Fr(-60692199, 100000000000000000), Fr(-30346099, 50000000000000000)),
        Delta=(Fr(94611439, 100000000000000000000000), Fr(1182643, 1250000000000000000000)),
        sdS0=(Fr(1245129, 50000000000), Fr(24902581, 1000000000000)),
        sdS1=(Fr(1245129, 50000000000), Fr(24902581, 1000000000000)),
        sdG0=(Fr(24902599, 1000000000000), Fr(124513, 5000000000)),
        sdG1=(Fr(24902599, 1000000000000), Fr(124513, 5000000000)),
        s_lo=(Fr(1305737, 100000), Fr(13057371, 1000000)),
        s_hi=(Fr(1305737, 100000), Fr(13057371, 1000000)),
    ),
    20000: dict(
        mS=(Fr(-9397573, 5000000000000000000), Fr(-3759029, 2000000000000000000)),
        mG=(Fr(-18795169, 10000000000000000000), Fr(-587349, 312500000000000000)),
        Delta=(Fr(22125253, 10000000000000000000000000), Fr(11062627, 5000000000000000000000000)),
        sdS0=(Fr(13858021, 10000000000000), Fr(6929011, 5000000000000)),
        sdS1=(Fr(13858021, 10000000000000), Fr(6929011, 5000000000000)),
        sdG0=(Fr(13858029, 10000000000000), Fr(1385803, 1000000000000)),
        sdG1=(Fr(13858029, 10000000000000), Fr(1385803, 1000000000000)),
        s_lo=(Fr(22226081, 10000000), Fr(11113041, 5000000)),
        s_hi=(Fr(22226081, 10000000), Fr(11113041, 5000000)),
    ),
}


def check_pins(r):
    """Pin every bracketed quantity of PINS[L] and the QT hypothesis."""
    L = r["L"]
    p = PINS[L]
    for key, val in (("mS", r["mS"]), ("mG", r["mG"])):
        lo, hi = p[key]
        check(lo <= val <= hi, "[%s] %s pin L=%d" % (BLOCK[0], key, L))
    delta = r["mS"] - r["mG"]
    lo, hi = p["Delta"]
    check(lo <= delta <= hi, "[%s] Delta pin L=%d" % (BLOCK[0], L))
    for key, sd in (("sdS", r["sdS"]), ("sdG", r["sdG"])):
        for i in (0, 1):
            lo, hi = p["%s%d" % (key, i)]
            check(lo <= sd[i] <= hi, "[%s] %s%d pin L=%d" % (BLOCK[0], key, i, L))
    if "s_lo" in p:
        lo, hi = p["s_lo"]
        check(lo <= r["s_lo"] <= hi, "[%s] s_lo pin L=%d" % (BLOCK[0], L))
    lo, hi = p["s_hi"]
    check(lo <= r["s_hi"] <= hi, "[%s] s_hi pin L=%d" % (BLOCK[0], L))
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
    check(K == 18, "[A] K_L")
    check(B == 942, "[A] B_L")
    check(n == 4 * 942 ** 4 * 945, "[A] n_L")
    check(math.isqrt(n) == 54556651, "[A] isqrt n_L")
    eta = Fr(59 ** L, 56 ** L * 59 ** (K + 1))
    check(eta * (2 * L + 12) < 1, "[A] inert upper side eta_L (2L+12) < 1")
    check(Fr(8 * (L - 1), 7) - 1 == Fr(3705, 7), "[A] exact criterion at 465")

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
    r465 = certificate(465)
    check_pins(r465)
    check(253 < r465["s_lo"] and r465["s_hi"] < 254, "[C] s in (253,254)")
    q_hi = 1 / (1 + r465["s_lo"] ** 2)
    check(q_hi < Fr(1, 60000), "[C] Cantelli q < 1/60000")
    check(Fr(1, 8) < 1 - (465 - 2) * q_hi, "[C] (MinL) at 465 in the sharp form")
    check(1 - (465 - 1) * q_hi > Fr(99, 100), "[C] (MinL) at 465 > 99/100")

    # ================================================================== [D]
    mark("D")
    r475 = certificate(475)
    check_pins(r475)
    check(r475["K"] == 19, "[D] K at 475 is odd")
    delta = r475["mS"] - r475["mG"]
    check(delta < 0, "[D] mean difference is NEGATIVE at 475")
    check(r475["s_lo"] is None, "[D] t above the S mean: no lower Cantelli branch")
    check(r475["t_hi"] >= r475["mS"], "[D] t_hi >= phi_S")
    check(r475["s_hi"] < 0, "[D] s_hi < 0")
    check(Fr(8 * (475 - 1), 7) - 1 == Fr(3785, 7), "[D] required s^2 >= 3785/7")
    check(sqrt_bracket(Fr(3785, 7))[0] > 23, "[D] required s > 23")
    check(r475["s_hi"] < 0, "[D] criterion fails at 475 (s <= 0)")

    # ================================================================== [E]
    mark("E")
    small_fail = [(41, 69), (95, 121), (145, 169), (193, 217), (239, 264),
                  (285, 310), (331, 355), (376, 401), (425, 449)]
    expected_fail = set()
    for a, b in small_fail:
        expected_fail.update(range(a, b + 1))
    for Kk in range(19, 80, 2):  # odd K blocks, clipped to 2024
        expected_fail.update(range(25 * Kk, min(25 * Kk + 24, 2024) + 1))
    seen_fail = set()
    seen_pass = set()
    undecided = []
    block_law_bad = []
    sign_bad = []
    qt_bad = []
    for LL in range(4, 2025):
        rr = certificate(LL)
        v = verdict(rr)
        if not rr["qt"]:
            qt_bad.append(LL)
        if v == "pass":
            seen_pass.add(LL)
        elif v == "fail":
            seen_fail.add(LL)
        else:
            undecided.append(LL)
        if 450 <= LL and (v == "pass") != (rr["K"] % 2 == 0):
            block_law_bad.append(LL)
        if (rr["mS"] - rr["mG"] > 0) != (rr["K"] % 2 == 0):
            sign_bad.append(LL)
    check(not undecided, "[E] every L in [4,2024] is decided two-sided")
    check(seen_fail == expected_fail, "[E] exact failing set")
    check(len(seen_pass) == 1012, "[E] 1012 lengths with (MinL) proved")
    check(len(seen_fail) == 1009, "[E] 1009 lengths failing the certificate")
    check(not block_law_bad, "[E] holds iff K even on [450,2024]")
    check(max(sign_bad) == 376, "[E] the last sign-law failure is L = 376")
    check(len(sign_bad) == 220, "[E] exactly 220 sign-law failures")
    check(min(sign_bad) == 25, "[E] the first sign-law failure is L = 25")
    check(not qt_bad, "[E] Theorem QT hypothesis at every swept L")

    # ================================================================== [F]
    mark("F")
    for LL in (500, 1000, 5000, 10000):
        rr = certificate(LL)
        check_pins(rr)
        check(verdict(rr) == "pass", "[F] certificate passes at L=%d" % LL)

    # ================================================================== [G]
    mark("G")
    if long:
        for LL in (15000, 20000):
            rr = certificate(LL)
            check_pins(rr)
            check(verdict(rr) == "fail", "[G] certificate fails at L=%d" % LL)
        r20 = certificate(20000)
        check(-r20["s_hi"] >= Fr(-2223, 1000), "[G] z_S >= -2223/1000 (audited bracket)")
        check(-r20["s_lo"] <= Fr(-2222, 1000), "[G] z_S <= -2222/1000 (audited bracket)")

    # ================================================================== [H]
    mark("H")
    killed = 0
    # mutation 1: K_L -> L//24; the 465 moment pin must reject it
    try:
        Kb = 465 // 24
        tabm = {d: tails(465, d, Kb) for d in range(0, 4)}
        m1m, _, _ = moments(465, Kb, tabm, "A" * 470 + "C")
        lo, hi = PINS[465]["mS"]
        check(lo <= m1m <= hi, "[H] mutation K_L -> L//24")
    except SystemExit:
        killed += 1
    # mutation 2: channel 19/20 -> 18/20; the normalisation identity must reject it
    try:
        direct = pd_direct(6, 1)
        check(sum(direct) == 19 ** (6 - 1) * 60, "[H] mutation of the normalisation base")
    except SystemExit:
        killed += 1
    # mutation 3: drop sqrt(n) from s at 465
    try:
        check((r465["mS"] - r465["t_hi"]) / r465["sdS"][1] > 253, "[H] mutation without sqrt(n)")
    except SystemExit:
        killed += 1
    # mutation 4: opposite parity law on [450,2024]; it must be violated
    opposite = all((LL in seen_pass) == (LL // 25 % 2 == 1)
                   for LL in range(450, 2025))
    check(not opposite, "[H] the opposite parity law is false")
    killed += 1
    check(killed == 4, "[H] four mutations killed")

    # ================================================================== end
    expected = {"A": 6, "B": 420, "C": 14, "D": 17, "E": 9, "F": 44, "H": 5}
    if long:
        expected["G"] = 24
    for tag, cnt in expected.items():
        assert COUNTS.get(tag, 0) == cnt, (tag, cnt, COUNTS.get(tag, 0))
    print("OK (%d exact checks)" % CHECKS[0])


if __name__ == "__main__":
    main()
