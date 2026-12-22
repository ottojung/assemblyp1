#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o2-selrule-506.md
(#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`).

Written for the audit; no code is shared with the packet verifier
`verify_506_x10_o2_selrule.py`, which is executed only as a black box in
the mutation block.  Standard library only.  Exact `int`/`Fraction`
arithmetic; logarithms are certified rational intervals from my own
`atanh` series after a binary *and* `4/3` range reduction (a different
reduction from the packet's), with a geometric remainder bound; square
roots are exact rational brackets from integer square roots at scale
`10^40`.  No floating point in any decision, no randomness, every block
is fatal on failure, and the check count is pinned.

Blocks:

  A. channel: row sums, the exact local factors `1 + K_1` and `K_2`, and
     the product formula for `d = 2, 3` differing coordinates;
  B. constants at `L = 400`: `Kguard`, `Jmax`, `G(50)`, `B`, `t`, the
     additive term `A`, the margin comparison, and the audited `H_0` pin
     from both sides;
  C. the exact thresholds at the calibrated margin (`H_1`, `H_2`,
     `H_1*`, `H_crit`, `Hs`), each pinned from both sides by certified
     brackets, and the exact facts behind the audit's repairs: where
     `KL_1 >= 20 s^2` stops holding, the `d = 2` failure of the claimed
     mean obstruction, and the exact derivative identity of Lemma 4.1;
  D. the mass-deficit integrality argument (`R-O2U-7`);
  E. the two-point constants: the exact KL series coefficients of the
     same-deficit pair, two-sided affinity brackets at scale `10^40`,
     every `z` pin of the note's table, the exact `1/2`-error thresholds
     recomputed from both sides (`6915` at `J = 30L`, `60215014` at
     `J = Jmax`), and the ladder `V_2`/`V_3` brackets;
  F. statement checks: the packet note and verifier contain no
     `axiom`/`sorry`/`admit`, the note keeps `O2`/`E13` open, and every
     pinned value above agrees with the value printed in the note;
  M. mutations: `12` black-box mutations of the packet verifier
     (constant, statement-level, direction, deleted-check and count-pin
     mutations), each required to make it exit nonzero.

Usage: python3 verify_506_x10_o2_selrule_audit.py [--quick]
`--quick` skips block M (development only); the default runs everything.
"""

from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PACKET = HERE / "verify_506_x10_o2_selrule.py"

CHECKS = 0
PINNED_FULL = 349
PINNED_QUICK = 321
TARGET = F(1, 2 ** 100)


def check(condition, message="check"):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


def block(name):
    print("block %s" % name)


# ------------------------------------------------------- certified ln / sqrt
def _atanh_bounds(z, target=TARGET):
    """(lo, hi) with lo <= atanh(z) <= hi, |z| <= 1/2, from the odd series."""
    z = F(z)
    if z == 0:
        return F(0), F(0)
    if z < 0:
        lo, hi = _atanh_bounds(-z, target)
        return -hi, -lo
    total = F(0)
    power = z
    k = 0
    while True:
        total += power / (2 * k + 1)
        power *= z * z
        k += 1
        if power / ((2 * k + 1) * (1 - z * z)) <= target:
            break
    tail = power / ((2 * k + 1) * (1 - z * z))
    return total, total + tail


_LN2 = None
_LN43 = None


def _ln2_bounds():
    global _LN2
    if _LN2 is None:
        a, b = _atanh_bounds(F(1, 3))
        _LN2 = (2 * a, 2 * b)
    return _LN2


def _ln43_bounds():
    global _LN43
    if _LN43 is None:
        a, b = _atanh_bounds(F(1, 7))
        _LN43 = (2 * a, 2 * b)
    return _LN43


def ln_bounds(q, target=TARGET):
    """Certified (lo, hi) with lo < ln(q) < hi.  Own range reduction:
    q = 2^e (4/3)^k r with r in [2/3, 4/3), then ln r = 2 atanh((r-1)/(r+1))."""
    q = F(q)
    if q <= 0:
        raise ValueError("ln of nonpositive")
    sign = 1
    if q < 1:
        q = 1 / q
        sign = -1
    e = 0
    while q >= 2:
        q /= 2
        e += 1
    k = 0
    while q >= F(4, 3):
        q /= F(4, 3)
        k += 1
    while q < F(2, 3):
        q *= F(4, 3)
        k -= 1
    z = (q - 1) / (q + 1)
    a_lo, a_hi = _atanh_bounds(z, target)
    l2_lo, l2_hi = _ln2_bounds()
    l43_lo, l43_hi = _ln43_bounds()
    if e >= 0:
        lo, hi = e * l2_lo + 2 * a_lo, e * l2_hi + 2 * a_hi
    else:
        lo, hi = e * l2_hi + 2 * a_lo, e * l2_lo + 2 * a_hi
    if k >= 0:
        lo, hi = lo + k * l43_lo, hi + k * l43_hi
    else:
        lo, hi = lo + k * l43_hi, hi + k * l43_lo
    if sign < 0:
        return -hi, -lo
    return lo, hi


SQ_SCALE = 10 ** 40


def sqrt_bounds(r):
    """r >= 0 rational; (lo, hi) with lo <= sqrt(r) <= hi."""
    p, q = r.numerator, r.denominator
    t = isqrt(p * q * SQ_SCALE * SQ_SCALE)
    return F(t, SQ_SCALE * q), F(t + 1, SQ_SCALE * q)


# ------------------------------------------------------- the read channel
def Kw(a, b):
    return F(19, 20) if a == b else F(1, 60)


def word_prob(word, y):
    out = F(1)
    for a, b in zip(word, y):
        out *= Kw(a, b)
    return out


def mixture(words, weights, d=2):
    return {y: sum(w * word_prob(v, y) for v, w in zip(words, weights))
            for y in product(range(4), repeat=d)}


def chi2(q, p):
    return sum((q[y] - p[y]) ** 2 / p[y] for y in q)


def kl_bounds(q, p):
    lo, hi = F(0), F(0)
    for y in q:
        a, b = ln_bounds(q[y] / p[y])
        lo += q[y] * a
        hi += q[y] * b
    return lo, hi


def affinity_bounds(q1, q2):
    lo, hi = F(0), F(0)
    for y in q1:
        a, b = sqrt_bounds(q1[y] * q2[y])
        lo += a
        hi += b
    return lo, hi


# ------------------------------------------------------- the constants
L0 = 400
H0 = 3014267
K1 = F(45472, 855)
ONE_PLUS_K1 = F(46327, 855)
K2 = ONE_PLUS_K1 ** 2 - 1
PINSKER = F(98, 75)


def Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


def Jmax(L):
    return 60 * L * Kguard(L)


def kl1_bounds(s):
    """Certified brackets of KL((1-s) K(a,.) + s K(b,.) || K(a,.)), a != b."""
    s = F(s)
    q0 = F(19, 20) - F(14, 15) * s
    q1 = F(1, 60) + F(14, 15) * s
    a = ln_bounds(q0 / F(19, 20))
    b = ln_bounds(q1 / F(1, 60))
    return q0 * a[0] + q1 * b[0], q0 * a[1] + q1 * b[1]


def main(quick=False):
    J = Jmax(L0)
    G_lo = 1 + 50 + 2 * ln_bounds(F(1944000 * J))[0] + 18 * ln_bounds(F(2))[0]
    G_hi = 1 + 50 + 2 * ln_bounds(F(1944000 * J))[1] + 18 * ln_bounds(F(2))[1]
    B_hi = 6 * ln_bounds(F(60))[1] + ln_bounds(F(3))[1]
    B_lo = 6 * ln_bounds(F(60))[0] + ln_bounds(F(3))[0]
    t_lo, t_hi = 50 * ln_bounds(F(2))[0], 50 * ln_bounds(F(2))[1]
    A_lo = (F(2, 3) * B_lo * t_lo + 3 + 2 * ln_bounds(F(3 * J))[0]
            + ln_bounds(F(7))[0])
    A_hi = (F(2, 3) * B_hi * t_hi + 3 + 2 * ln_bounds(F(3 * J))[1]
            + ln_bounds(F(7))[1])

    # ------------------------------------------------------------ A
    block("A: channel and exact local factors")
    for a in range(4):
        check(sum(Kw(a, y) for y in range(4)) == 1, "K row sums to 1")
    check(sum(Kw(0, y) for y in range(4)) == 1, "row sum, a = 0")
    check(sum(Kw(0, y) ** 2 / Kw(0, y) for y in range(4)) == 1, "agreeing factor 1")
    check(sum(Kw(0, y) ** 2 / Kw(1, y) for y in range(4)) == ONE_PLUS_K1,
          "differing factor = 46327/855")
    check(K1 == ONE_PLUS_K1 - 1, "K_1 = factor - 1")
    check(K2 == (1 + K1) ** 2 - 1, "K_2 = (1+K_1)^2 - 1")
    check(K2 == F(2145459904, 731025), "K_2 pin")
    check(F(2934) < K2 < F(2935), "2934 < K_2 < 2935")
    for d in (2, 3):
        ys = list(product(range(4), repeat=d))
        q = {y: word_prob((0,) * d, y) for y in ys}
        p = {y: word_prob((1,) * d, y) for y in ys}
        check(chi2(q, p) + 1 == (1 + K1) ** d,
              "product formula at d = %d" % d)
    # the exact one-coordinate identity chi2 = s^2 K_1
    for s in (F(1, 400), F(1, 2), F(2, 3)):
        q = mixture([(0,), (1,)], [1 - s, s], d=1)
        p = mixture([(0,)], [1], d=1)
        check(chi2(q, p) == s * s * K1, "one-coordinate chi2 = s^2 K_1")

    # ------------------------------------------------------------ B
    block("B: constants at L = 400")
    check(Kguard(400) == 26214800, "Kguard(400) pin")
    check(J == 629155200000, "Jmax(400) pin")
    check(F(14677, 100) < G_lo, "G(50) lower pin")
    check(G_hi < F(14678, 100), "G(50) upper pin")
    check(G_hi < L0, "the calibrated margin is below L")
    check(L0 - G_hi > 253, "L - G(50) > 253")
    check(F(2566, 100) < B_lo < B_hi < F(2567, 100), "25.66 < B < 25.67")
    check(F(3465, 100) < t_lo < t_hi < F(3466, 100), "34.65 < t < 34.66")
    check(F(654) < A_lo < A_hi < F(655), "654 < A < 655")
    check(A_lo > 4 * G_hi, "the additive term dominates the margin")
    # the audited H_0 pin, both sides (imported from the uniform note)
    T_lo = L0 - G_hi - 50
    T_hi = L0 - G_lo - 50
    check(F(20322, 100) < T_lo < T_hi < F(20323, 100), "T in (203.22, 203.23)")
    check(H0 * H0 * T_lo >= J * K2, "audited H_0 lower boundary")
    check((H0 - 1) * (H0 - 1) * T_hi < J * K2, "audited H_0 upper boundary")

    # ------------------------------------------------------------ C
    block("C: thresholds at the calibrated margin, both sides")

    def crit_suff(h, c, v):
        lhs = F(J * c, h * h) - G_hi - A_hi
        if lhs <= 0:
            return False
        return lhs * lhs * h * h > 2 * J * v * t_hi

    def crit_certainly_fails(h, c, v):
        lhs = F(J * c, h * h) - G_lo - A_lo
        if lhs <= 0:
            return True
        return lhs * lhs * h * h <= 2 * J * v * t_lo

    def threshold(c, v, limit=10 ** 9):
        check(crit_suff(1, c, v), "criterion at h = 1")
        lo, hi = 1, limit
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if crit_suff(mid, c, v):
                lo = mid
            else:
                hi = mid - 1
        check(crit_suff(lo, c, v), "criterion at the threshold")
        check(crit_certainly_fails(lo + 1, c, v), "criterion fails at threshold+1")
        return lo

    H1 = threshold(20, K2)
    H2 = threshold(PINSKER, K2)
    H1s = threshold(K1 / 2, K1)
    check(H1 == 32767, "H_1 = 32767")
    check(H2 == 2286, "H_2 = 2286")
    check(H1s == 117540, "H_1* = 117540")
    check(H2 < H1 < H1s, "the threshold chain")
    check(H1 < H0 and H2 < H0, "all thresholds far below H_0")

    def xcrit(h):
        return F(J) * (K1 / 2) / (h * h)

    check(xcrit(H0) < G_lo + A_lo, "at H_0 even the limit coefficient cannot pay")
    lo, hi = 1, 10 ** 7
    while lo < hi:
        mid = (lo + hi) // 2
        if xcrit(mid) <= G_lo + A_lo:
            hi = mid
        else:
            lo = mid + 1
    Hcrit = lo
    check(Hcrit == 144503, "H_crit = 144503")
    check(xcrit(Hcrit - 1) > G_hi + A_hi, "H_crit is minimal")

    # Hs: smallest H with J KL_1(1/H) <= G + A, pinned from BOTH sides
    def hs_below(H):
        return F(J) * kl1_bounds(F(1, H))[1] <= G_lo + A_lo

    def hs_above(H):
        return F(J) * kl1_bounds(F(1, H))[0] > G_hi + A_hi

    lo, hi = 1, 10 ** 7
    while lo < hi:
        mid = (lo + hi) // 2
        if hs_below(mid):
            hi = mid
        else:
            lo = mid + 1
    Hs = lo
    check(Hs == 144493, "Hs = 144493")
    check(hs_below(Hs), "Hs upper side (certified)")
    check(hs_above(Hs - 1), "Hs lower side (certified)")
    check(abs(Hs - Hcrit) <= 10, "Hs and Hcrit agree to 10")

    # the exact range of KL_1 >= 20 s^2: valid at 1/400, false at 1/48
    check(kl1_bounds(F(1, 400))[0] >= 20 * F(1, 400) ** 2,
          "KL_1 >= 20 s^2 at s = 1/400")
    check(kl1_bounds(F(1, 48))[1] < 20 * F(1, 48) ** 2,
          "KL_1 < 20 s^2 at s = 1/48 (the range matters)")

    # the floor case at s = 1/400 is already paid at h = H_1
    floor_lhs = F(J * 98, 75) * F(1, 400) ** 2 - G_hi - A_hi
    floor_rhs = F(1, 400) * sqrt_bounds(2 * J * K2 * t_hi)[1]
    check(floor_lhs > floor_rhs, "the Pinsker floor pays at s = 1/400, h = H_1")

    # the note's mean obstruction needs d = 1: at d = 2 it fails
    check(F(J) * 2 * kl1_bounds(F(1, Hs))[0] > G_hi + A_hi,
          "d = 2 breaks the claimed mean obstruction at Hs")

    # the two-word chi2_max: the imported one-word bound K_2 s_W^2 is not a
    # bound for a two-word submodel
    ws = [(0, 0), (0, 1), (1, 1)]
    bs = [F(4, 10), F(5, 10), F(1, 10)]
    ys = list(product(range(4), repeat=2))
    qq = {y: sum(b * word_prob(w, y) for w, b in zip(ws, bs)) for y in ys}
    sW = 1 - bs[0] - bs[1]
    mx = max(chi2(qq, {y: word_prob(w, y) for y in ys}) for w in ws[:2])
    check(mx == F(876552376, 18275625), "the two-word chi2_max instance")
    check(mx > K2 * sW * sW, "chi2_max(W) <= K_2 s_W^2 fails at a two-word W")

    # Lemma 4.1: the delivered derivative identity is false; the corrected one
    # is exact.  Log-linear forms: {base: coefficient} for sum c ln(base).
    def form_add(x, y, scale=1):
        out = dict(x)
        for b, c in y.items():
            out[b] = out.get(b, F(0)) + scale * c
            if out[b] == 0:
                del out[b]
        return out

    def kl_form(q, p):
        out = {}
        for y in q:
            if q[y]:
                out = form_add(out, {q[y]: q[y]}, 1)
                out = form_add(out, {p[y]: -q[y]}, 1)
        return out

    s = F(1, 3)
    p = {y: Kw(0, y) for y in range(4)}
    r = {y: Kw(1, y) for y in range(4)}
    q = {y: (1 - s) * p[y] + s * r[y] for y in range(4)}
    deriv = {}
    for y in range(4):
        deriv = form_add(deriv, {q[y]: r[y] - p[y]}, 1)
        deriv = form_add(deriv, {p[y]: -(r[y] - p[y])}, 1)
    claimed = form_add(kl_form(r, p), kl_form(p, q))
    expected = form_add({}, kl_form(r, q), -1)
    check(deriv != claimed, "the delivered Lemma 4.1 identity is false at s = 1/3")
    check(form_add(deriv, claimed, -1) == expected,
          "d/ds KL_1 = KL(r||p) + KL(p||q_s) - KL(r||q_s) exactly")
    for sv in (F(1, 400), F(1, 100), F(1, 10), F(1, 2)):
        qv = {y: (1 - sv) * p[y] + sv * r[y] for y in range(4)}
        lo, hi = F(0), F(0)
        for y in range(4):
            a, b = ln_bounds(qv[y] / p[y])
            lo += (r[y] - p[y]) * a
            hi += (r[y] - p[y]) * b
        check(lo > 0, "the derivative of KL_1 is positive at s = %s" % sv)

    # the M = L values with the same worst-case additive term
    def threshold_M(M, c, v, limit=10 ** 9):
        lo, hi = 1, limit
        while lo < hi:
            mid = (lo + hi + 1) // 2
            lhs = F(J * c, mid * mid) - M - A_hi
            if lhs > 0 and lhs * lhs * mid * mid > 2 * J * v * t_hi:
                lo = mid
            else:
                hi = mid - 1
        return lo

    check(threshold_M(F(L0), 20, K2) == 32129, "M = L one-word value 32129")
    check(threshold_M(F(L0), PINSKER, K2) == 2282, "M = L floor value 2282")
    check(threshold_M(F(L0), K1 / 2, K1) == 105178, "M = L limit value 105178")

    # ------------------------------------------------------------ D
    block("D: the mass-deficit integrality")
    for h in (400, 1200, 3014267):
        check(gcd(h, h - 1) == 1, "gcd(h, h-1) = 1")
        check((h - 1) * (h - 2) % h != 0, "h does not divide (h-1)(h-2)")
    for h in (400, 1200):
        sols = [(M, M * (h - 1) // h) for M in range(1, h + 1)
                if (M * (h - 1)) % h == 0]
        check(sols == [(h, h - 1)], "the only solution at M <= h is (h, h-1)")

    # ------------------------------------------------------------ E
    block("E: the two-point obstruction")

    def pair(s):
        return (mixture([(0, 0), (0, 1)], [1 - s, s]),
                mixture([(0, 0), (0, 1), (1, 1)], [1 - s, s / 2, s / 2]))

    def zbounds(h, reads, m=2):
        s = F(m, h)
        q1, q2 = pair(s)
        check(sum(q1.values()) == 1 and sum(q2.values()) == 1,
              "the pair is a probability at h = %d" % h)
        check(all(v > 0 for v in q1.values()) and all(v > 0 for v in q2.values()),
              "positive laws at h = %d" % h)
        r_lo, r_hi = affinity_bounds(q1, q2)
        check(r_hi < 1, "affinity below 1 at h = %d" % h)
        return reads * (1 - r_hi), reads * (1 - r_lo)

    def z_threshold(reads, m=4):
        lo, hi = 400, 10 ** 9
        while lo < hi:
            mid = (lo + hi) // 2
            if zbounds(mid, reads, m)[0] <= F(1, 4):
                hi = mid
            else:
                lo = mid + 1
        check(zbounds(lo, reads, m)[0] <= F(1, 4), "z <= 1/4 at the threshold")
        check(zbounds(lo - 1, reads, m)[1] > F(1, 4), "z > 1/4 below the threshold")
        return lo

    # the exact KL series coefficients, own polynomial arithmetic
    N = 5

    def pmul(X, Y):
        Z = [F(0)] * N
        for i, a in enumerate(X):
            for j, b in enumerate(Y):
                if i + j < N:
                    Z[i + j] += a * b
        return Z

    def padd(X, Y):
        return [a + b for a, b in zip(X, Y)]

    def plog(X):
        X0 = X[0]
        u = [a / X0 for a in X]
        u[0] = F(0)
        out = [F(0)] * N
        pw = u[:]
        for k in range(1, N):
            out = padd(out, [F((-1) ** (k + 1), k) * a for a in pw])
            pw = pmul(pw, u)
        return out

    coef = [F(0)] * N
    for y in product(range(4), repeat=2):
        q1 = [word_prob((0, 0), y), word_prob((0, 1), y) - word_prob((0, 0), y)]
        q2 = [word_prob((0, 0), y),
              (word_prob((0, 1), y) + word_prob((1, 1), y)) / 2 - word_prob((0, 0), y)]
        q1 += [F(0)] * (N - len(q1))
        q2 += [F(0)] * (N - len(q2))
        l1, l2 = plog(q1), plog(q2)
        coef = padd(coef, pmul(q1, [a - b for a, b in zip(l1, l2)]))
    check(coef[0] == 0 and coef[1] == 0, "KL has no constant or linear term")
    direct2 = sum((word_prob((1, 1), y) - word_prob((0, 1), y)) ** 2
                  / word_prob((0, 0), y) for y in product(range(4), repeat=2)) / 8
    check(coef[2] == direct2, "the s^2 coefficient equals its closed form")
    check(coef[2] == F(263322668, 731025), "the s^2 coefficient pin")
    check(coef[3] == F(-2824963528142336, 7125300675), "the s^3 coefficient pin")
    check(coef[4] == F(3810929290122005033696, 7716700631025), "the s^4 coefficient pin")

    # the note's z pins, now from both sides
    zlo, zhi = zbounds(H0, J, 1)
    check(6 < zlo and zhi < 7, "z at (H_0, Jmax, m = 1) in (6, 7)")
    zlo, zhi = zbounds(H0, J, 2)
    check(24 < zlo and zhi < 25, "z at (H_0, Jmax, m = 2) in (24, 25)")
    zlo, zhi = zbounds(H0, J, 4)
    check(99 < zlo and zhi < 100, "z at (H_0, Jmax, m = 4) in (99, 100)")
    zlo, zhi = zbounds(10 ** 7, J, 2)
    check(2 < zlo and zhi < 3, "z at (10^7, Jmax, m = 2) in (2, 3)")
    zlo, zhi = zbounds(10 ** 5, 12000, 4)
    check(zhi < F(1, 100), "z at (10^5, 30L, m = 4) below 1/100")
    # the exact half-error thresholds, recomputed from both sides
    check(z_threshold(12000) == 6915, "the J = 30L, m = 4 threshold is 6915")
    check(z_threshold(J) == 60215014, "the J = Jmax, m = 4 threshold is 60215014")
    # the note's delivered Jmax threshold does not satisfy z <= 1/4
    zlo, zhi = zbounds(60191641, J, 4)
    check(zlo > F(1, 4), "at h = 60191641 the true z exceeds 1/4")
    # vacuity at the ladder masses and at s = 1/2
    q1 = mixture([(0, 0), (0, 1)], [F(1, 2), F(1, 2)])
    q2 = mixture([(0, 0), (0, 1), (1, 0)], [F(1, 3)] * 3)
    klo, khi = kl_bounds(q1, q2)
    check(F(34, 100) < klo and khi < F(35, 100), "V_2 vs V_3 KL in (0.34, 0.35)")
    r_lo, r_hi = affinity_bounds(q1, q2)
    check(12000 * (1 - r_hi) > F(81, 19), "V_2/V_3 vacuous at J = 30L")
    q1, q2 = pair(F(1, 2))
    r_lo, r_hi = affinity_bounds(q1, q2)
    check(12000 * (1 - r_hi) > F(81, 19), "the bound is vacuous at s = 1/2, J = 30L")

    # ------------------------------------------------------------ F
    block("F: statement checks")
    note = (HERE / "x10-o2-selrule-506.md").read_text()
    packet = PACKET.read_text()
    for token in ("axiom", "sorry", "admit"):
        check((" " + token + " ") not in note.lower().replace("`", " "),
              "the note contains no %s" % token)
        check((" " + token + " ") not in packet,
              "the packet verifier contains no %s" % token)
    check("O2 stays **OPEN**" in note or "`O2` stays **OPEN**" in note,
          "the note keeps O2 open")
    check("E13" in note, "the note names E13")
    check("epsilon = 1/20" in note or "`epsilon = 1/20`" in note,
          "the note states exactly epsilon = 1/20")
    # the pinned values printed in the note
    for text in ("32767", "2286", "117540", "144503", "144493", "6915",
                 "60215014", "263322668/731025", "146.77"):
        check(text in note, "the note prints %s" % text)

    # ------------------------------------------------------------ M
    if not quick:
        block("M: black-box mutations of the packet verifier")
        src = packet
        mutations = [
            ("PINNED = 330", "PINNED = 329", "the check-count pin"),
            ("K1 = Fraction(45472, 855)", "K1 = Fraction(45471, 855)", "K_1"),
            ("check(K2 == Fraction(2145459904, 731025), \"K_2 pin\")",
             "check(K2 == Fraction(2145459905, 731025), \"K_2 pin\")",
             "the K_2 statement"),
            ("H0 = 3014267", "H0 = 3014268", "H_0"),
            ("check(g_hi < L0, \"the calibrated margin is below L\")",
             "check(g_hi > L0, \"the calibrated margin is below L\")",
             "the margin direction"),
            ("check(H1 == 32767, \"H_1 = 32767\")",
             "check(H1 == 32768, \"H_1 = 32767\")", "H_1"),
            ("check(not criterion(H1 + 1, 20, K2), \"H_1 is maximal\")",
             "check(criterion(H1 + 1, 20, K2), \"H_1 is maximal\")",
             "the maximality statement"),
            ("check(H2 == 2286, \"H_2 = 2286\")",
             "check(H2 == 2287, \"H_2 = 2286\")", "H_2"),
            ("check(H2 < H1 < H1s < Hcrit < H0, \"the threshold chain\")",
             "check(H2 < H1s < H1 < Hcrit < H0, \"the threshold chain\")",
             "the threshold chain statement"),
            ("check(Hs == 144493, \"Hs = 144493\")",
             "check(Hs == 144494, \"Hs = 144493\")", "Hs"),
            ("check(H30 == 6915, \"the J = 30L, m = 4 threshold for a 1/2 error sum is 6915\")",
             "check(H30 == 6916, \"the J = 30L, m = 4 threshold for a 1/2 error sum is 6915\")",
             "the 30L threshold"),
            ("check(z30 < Fraction(1, 100), \"z at (10^5, 30L, m = 4) below 1/100\")",
             "check(z30 < Fraction(1, 1000), \"z at (10^5, 30L, m = 4) below 1/100\")",
             "the z cap direction"),
            ("check(coef[2] == Fraction(263322668, 731025), \"the s^2 coefficient pin\")",
             "check(coef[2] == Fraction(263322669, 731025), \"the s^2 coefficient pin\")",
             "the KL series pin"),
            ("check(sum(Kw(a, y) for y in range(4)) == 1, \"K row sums to 1\")",
             "check(sum(Kw(a, y) for y in range(4)) == 2, \"K row sums to 1\")",
             "the channel row sum"),
        ]
        for old, new, name in mutations:
            check(src.count(old) == 1, "mutation site is unique: " + name)
            with tempfile.TemporaryDirectory() as td:
                path = Path(td) / "mutated.py"
                path.write_text(src.replace(old, new))
                res = subprocess.run([sys.executable, str(path)],
                                     capture_output=True, text=True, timeout=900)
                check(res.returncode != 0, "mutation is killed: " + name)

    global PINNED_FULL, PINNED_QUICK
    if quick:
        check(CHECKS == PINNED_QUICK, "pinned quick check count")
    else:
        check(CHECKS == PINNED_FULL, "pinned full check count")
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main("--quick" in sys.argv[1:])
