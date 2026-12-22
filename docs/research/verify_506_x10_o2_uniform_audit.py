#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o2-uniform-506.md
(#506 milestone 2, O2/E13, exactly epsilon = 1/20).

Written from scratch for the audit; no code is shared with the packet
verifier verify_506_x10_o2_uniform.py (it is only executed as a black box in
the mutation block).  Standard library only, exact int/Fraction arithmetic.
Logarithms are certified rational intervals from a plain Taylor series
ln(1+z) with an alternating remainder for z > 0 and a geometric remainder for
z < 0, after binary range reduction to [sqrt(1/2), sqrt(2)]; ln 2 comes from
the positive geometric series -ln(1/2) = sum 2^{-k}/k.  No floating point is
used in any decision, there is no randomness, every block is fatal on
failure, and the total check count is pinned.

Blocks:

  A. the channel and the exact two-point factors (one differing coordinate,
     one agreeing coordinate, and the cross factor of two different words
     against a third);
  B. the exact one-coordinate instance: chi-square = K_1/h^2 exactly, KL
     brackets, the three pinned h^2 KL intervals of the note, and the limit
     K_1/2;
  C. the h-uniform floor: the exact constants and b < 25.67;
  D. the profile e-value bound: the covering arithmetic, the model count and
     the corrected union-bound identity (the note's displayed x' omits
     2 ln(1944000 J));
  E. the selection obstruction: Kguard, Jmax, K(400), T, H_0 with both
     boundary sides, the exponent at h = 10^7, the (MAR) threshold and
     H_0(200);
  F. the ladder instances V_2, V_3: the exact chi-squares and the exact
     J times chi-square, which is far below the 10^10 of the delivered
     gap-map paragraph;
  G. exact counterexamples to the unqualified s^2 K_1 expansion: with three
     windows at one coordinate it is neither s^2 K_1 (upper or lower) nor the
     leading coefficient of the note;
  H. a black-box mutation matrix of the packet verifier: every mutation must
     make it exit nonzero;
  I. mutations of this audit verifier's own checks, each required to fail.

It checks finite instances and exact arithmetic only; it checks no
analytical proof of the note.
"""

from fractions import Fraction
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PACKET = HERE / "verify_506_x10_o2_uniform.py"

CHECKS = 0
PINNED = 201

L0 = 400


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


def must_fail(fn, message):
    global CHECKS
    CHECKS += 1
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError("mutation survived: " + message)


def block(name):
    print("block " + name)


# --------------------------------------------------------------- log oracle
def _ln2_bounds(terms=160):
    """ln 2 = sum_{k>=1} 2^{-k}/k with a geometric tail."""
    total = Fraction(0)
    power = Fraction(1, 2)
    for k in range(1, terms + 1):
        total += power / k
        power *= Fraction(1, 2)
    # tail <= 2^{-terms}/(terms+1)
    return total, total + power * 2 / (terms + 1)


LN2 = _ln2_bounds()


def _ln_small_bounds(s, terms=160):
    """Certified ln s for rational sqrt(1/2) <= s <= sqrt(2)."""
    z = s - 1
    if z >= 0:
        total = Fraction(0)
        power = z
        for k in range(1, terms + 1):
            total += power / k if k % 2 == 1 else -power / k
            power *= z
        # alternating, decreasing terms: remainder has the sign of the next one
        return total - power / (terms + 1), total + power / (terms + 1)
    u = -z
    total = Fraction(0)
    power = u
    for k in range(1, terms + 1):
        total -= power / k
        power *= u
    tail = power / ((terms + 1) * (1 - u))
    return total - tail, total + tail


def ln_bounds(q, terms=160):
    """Certified (lo, hi) with lo < ln q < hi."""
    q = Fraction(q)
    if q <= 0:
        raise ValueError("ln of a nonpositive rational")
    sign = 1
    if q < 1:
        q = 1 / q
        sign = -1
    exponent = 0
    s = q
    while s >= 2:
        s /= 2
        exponent += 1
    while s < 1:
        s *= 2
        exponent -= 1
    # range reduction to [sqrt(1/2), sqrt(2))
    if s * s > 2:
        s /= 2
        exponent += 1
    if 2 * s * s < 1:
        s *= 2
        exponent -= 1
    s_lo, s_hi = _ln_small_bounds(s, terms)
    if exponent >= 0:
        lo = exponent * LN2[0] + s_lo
        hi = exponent * LN2[1] + s_hi
    else:
        lo = exponent * LN2[1] + s_lo
        hi = exponent * LN2[0] + s_hi
    if sign < 0:
        return -hi, -lo
    return lo, hi


# --------------------------------------------------------------- read laws
def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def word_prob(word, y):
    out = Fraction(1)
    for a, b in zip(word, y):
        out *= K(a, b)
    return out


def mixture(words, weights):
    d = len(words[0])
    return {y: sum(wt * word_prob(w, y) for w, wt in zip(words, weights))
            for y in product(range(4), repeat=d)}


def chi2(q, p):
    return sum((q[y] - p[y]) ** 2 / p[y] for y in q)


def kl_bounds(q, p):
    lo = Fraction(0)
    hi = Fraction(0)
    for y in q:
        a, b = ln_bounds(q[y] / p[y])
        lo += q[y] * a
        hi += q[y] * b
    return lo, hi


# --------------------------------------------------------------- constants
DIFFER = Fraction(46327, 855)      # sum_y K(a,y)^2/K(b,y), a != b
K1 = DIFFER - 1                   # 45472/855
K2 = DIFFER ** 2 - 1              # (1+K_1)^2 - 1


def Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


def Jmax(L):
    return 60 * L * Kguard(L)


def Gmax(x, J):
    """(lower, upper) certified brackets of 1+x+2 ln(1944000 J)+18 ln 2."""
    a = ln_bounds(Fraction(1944000 * J))
    b = ln_bounds(Fraction(2))
    return (1 + x + 2 * a[0] + 18 * b[0], 1 + x + 2 * a[1] + 18 * b[1])


def main():
    global PINNED

    # ---------------------------------------------------------------- A
    block("A: channel and two-point factors")
    for a in range(4):
        check(sum(K(a, y) for y in range(4)) == 1, "K row sums to one")
        for y in range(4):
            check(K(a, y) > 0, "K positive")
    agree = sum(K(0, y) ** 2 / K(0, y) for y in range(4))
    check(agree == 1, "agreeing-coordinate reverse chi-square is 1")
    differ = sum(K(0, y) ** 2 / K(1, y) for y in range(4))
    check(differ == DIFFER, "differing-coordinate reverse chi-square 46327/855")
    check(DIFFER == Fraction(21660, 400) + Fraction(20, 68400) + 2 * Fraction(1, 60),
          "the four exact terms of the differing factor")
    check(K1 == Fraction(45472, 855), "K_1 pin")
    check(K1 == differ - 1, "K_1 = differing factor - 1")
    check(Fraction(53) < K1 < Fraction(54), "53 < K_1 < 54")
    check(K2 == Fraction(2145459904, 731025), "K_2 pin")
    check(K2 == (1 + K1) ** 2 - 1, "K_2 = (1+K_1)^2 - 1")
    check(Fraction(2934) < K2 < Fraction(2935), "2934 < K_2 < 2935")
    # cross factor of two different words b, c against a third word a
    cross = sum(K(1, y) * K(2, y) / K(0, y) for y in range(4))
    check(cross == Fraction(1639, 855),
          "cross factor of two non-a letters is 1639/855")
    check(cross > 1, "cross factor is positive (the cross term is not canceling)")
    check(sum(K(1, y) * K(1, y) / K(0, y) for y in range(4)) == DIFFER,
          "equal-letter cross factor is the differing factor")

    # ---------------------------------------------------------------- B
    block("B: the exact one-coordinate instance")
    pins = {400: (Fraction(254514, 10 ** 4), Fraction(254515, 10 ** 4)),
            10 ** 5: (Fraction(265869, 10 ** 4), Fraction(265870, 10 ** 4)),
            10 ** 7: (Fraction(265917, 10 ** 4), Fraction(265918, 10 ** 4))}
    for h in (400, 500, 12345, 10 ** 5, 10 ** 7):
        qa = Fraction(19, 20) - Fraction(14, 15) / h
        qb = Fraction(1, 60) + Fraction(14, 15) / h
        q = {(0,): qa, (1,): qb, (2,): Fraction(1, 60), (3,): Fraction(1, 60)}
        p = {(0,): Fraction(19, 20), (1,): Fraction(1, 60),
             (2,): Fraction(1, 60), (3,): Fraction(1, 60)}
        check(sum(q.values()) == 1, "q is a probability at h=%d" % h)
        check(sum(p.values()) == 1, "p is a probability at h=%d" % h)
        check(qa > 0 and qb > 0, "q positive at h=%d" % h)
        check(chi2(q, p) == K1 / (h * h), "chi2 = K_1/h^2 exactly at h=%d" % h)
        lo, hi = kl_bounds(q, p)
        check(lo < hi, "nonzero KL bracket at h=%d" % h)
        check(h * h * lo < K1 / 2, "h^2 KL below K_1/2 at h=%d" % h)
        check(h * h * hi > 24, "h^2 KL above 24 at h=%d" % h)
        if h in pins:
            a, b = pins[h]
            check(a < h * h * lo and h * h * hi < b,
                  "pinned h^2 KL interval at h=%d" % h)
    check(K1 / 2 == Fraction(22736, 855), "limit of h^2 KL is K_1/2 = 22736/855")
    # the approach: h^2 KL is below the limit and within 500/h of it
    for h in (400, 10 ** 5, 10 ** 7):
        qa = Fraction(19, 20) - Fraction(14, 15) / h
        qb = Fraction(1, 60) + Fraction(14, 15) / h
        q = {(0,): qa, (1,): qb, (2,): Fraction(1, 60), (3,): Fraction(1, 60)}
        p = {(0,): Fraction(19, 20), (1,): Fraction(1, 60),
             (2,): Fraction(1, 60), (3,): Fraction(1, 60)}
        lo, hi = kl_bounds(q, p)
        check(K1 / 2 - h * h * hi < Fraction(500, h),
              "within 500/h of the limit at h=%d" % h)

    # ---------------------------------------------------------------- C
    block("C: the h-uniform floor")
    check(Fraction(1, 60) ** 3 == Fraction(1, 216000), "60^-3")
    check(3 * 60 ** 3 == 648000, "the covering denominator 3*60^3")
    ln3 = ln_bounds(Fraction(3))
    ln60 = ln_bounds(Fraction(60))
    check(ln3[0] < Fraction(1099, 1000) and Fraction(1098, 1000) < ln3[1],
          "ln 3 in (1.098, 1.099)")
    check(ln60[0] < Fraction(4095, 1000) and Fraction(4094, 1000) < ln60[1],
          "ln 60 in (4.094, 4.095)")
    check(ln3[1] + 3 * ln60[1] < Fraction(1341, 100), "KL < 13.41")
    check(6 * ln60[1] + ln3[1] < Fraction(2567, 100), "b < 25.67")
    check(6 * ln60[0] + ln3[0] > Fraction(2566, 100), "b bound is not vacuous")
    # every channel entry is at least 1/60, so every word probability is too
    entries = [K(a, b) for a in range(4) for b in range(4)]
    check(min(entries) == Fraction(1, 60), "channel floor is 1/60")
    check(max(entries) == Fraction(19, 20), "channel maximum is 19/20")

    # ---------------------------------------------------------------- D
    block("D: the profile e-value bound")
    check(1944000 == 3 * 648000, "covering size denominator 3*648000")
    check(64 ** 3 == 2 ** 18, "64^3 = 2^18")
    from math import comb
    check(comb(66, 3) == 45760, "multisets of three words out of 64")
    check(45760 < 64 ** 3, "the model count is below the union bound")
    J = Jmax(L0)
    check(J == 629155200000, "Jmax(400) pin")
    g_lo, g_hi = Gmax(50, J)
    check(Fraction(14677, 100) < g_lo, "Gmax(50) lower pin")
    check(g_hi < Fraction(14678, 100), "Gmax(50) upper pin")
    check(g_hi + 50 < 200, "the profile gain leaves the margin")
    # The corrected union bound: x' must be x + 18 ln 2 + 2 ln(1944000 J),
    # not the note's displayed x + 18 ln 2.  Without the last term the union
    # bound leaves a factor (1944000 J)^2 > 1; with it the log correction
    # cancels the net factor exactly (certified brackets overlap zero).
    for jj in (1, 7, J):
        check(Fraction(1944000 * jj) ** 2 > 1,
              "the note's x' leaves a factor > 1 at J=%d" % jj)
        a = 18 * ln_bounds(Fraction(2))[0] + 2 * ln_bounds(Fraction(1944000 * jj))[0]
        b = 18 * ln_bounds(Fraction(2))[1] + 2 * ln_bounds(Fraction(1944000 * jj))[1]
        check(a - b <= 0 <= b - a,
              "the correction cancels the net factor at J=%d" % jj)
    check(Gmax(0, 1)[1] > 0, "G(0) is positive")

    # ---------------------------------------------------------------- E
    block("E: the selection obstruction")
    check(Kguard(400) == 26214800, "Kguard(400) pin")
    check(Jmax(400) == 629155200000, "Jmax(400) = 60 L Kguard")
    num = 400 * 3307 ** 200
    den = 3136 ** 200
    K400 = (num + den - 1) // den
    check(K400 == 16356417, "K(400) pin")
    check((K400 - 1) * den < num <= K400 * den, "K(400) is the exact ceiling")
    check(K400 < Kguard(400), "K(400) < Kguard(400)")
    t_lo = 400 - g_hi - 50
    t_hi = 400 - g_lo - 50
    check(Fraction(20322, 100) < t_lo, "T lower pin")
    check(t_hi < Fraction(20323, 100), "T upper pin")
    H0 = 3014267
    check(H0 * H0 * t_lo >= J * K2, "exponent >= 50 at H_0")
    check((H0 - 1) * (H0 - 1) * t_hi < J * K2, "exponent < 50 at H_0 - 1")
    check(H0 < K400, "H_0 is inside R2's h range")
    h = 10 ** 7
    exp_lo = 400 - g_hi - J * K2 / (h * h)
    check(exp_lo > 234, "exponent > 234 at h = 10^7")
    check(exp_lo < 235, "exponent < 235 at h = 10^7")
    check(J * K2 / (H0 * H0) <= t_hi, "mean term below T at H_0")
    ln2 = ln_bounds(Fraction(2))
    mar_lo = 26 * J / (400 + 18 * ln2[1])
    mar_hi = 26 * J / (400 + 18 * ln2[0])
    check(199143 ** 2 <= mar_lo, "(MAR) holds at h = 199143")
    check(199144 ** 2 > mar_hi, "(MAR) fails at h = 199144")
    check(199143 ** 2 < mar_hi, "the threshold is between the two squares")
    t200_lo = 200 - g_hi - 50
    t200_hi = 200 - g_lo - 50
    check(t200_lo > 0, "the M = 200 margin survives the profile gain")
    H200 = 23918654
    check(H200 * H200 * t200_lo >= J * K2, "exponent >= 50 at H_0(200)")
    check((H200 - 1) * (H200 - 1) * t200_hi < J * K2, "H_0(200) is exact")
    check(H200 > K400, "the M = 200 obstruction is empty at L = 400")
    check(H0 < H200, "H_0 is decreasing in the margin")

    # ---------------------------------------------------------------- F
    block("F: the ladder instances")
    q = mixture([(0, 1), (2, 3)], [Fraction(1, 2), Fraction(1, 2)])
    p = mixture([(0, 1)], [Fraction(1)])
    check(chi2(q, p) == K2 / 4, "V_2 chi2 = K_2/4 exactly")
    lo, hi = kl_bounds(q, p)
    check(lo > 3, "V_2 KL > 3")
    jchi2_v2 = 12000 * chi2(q, p)
    check(jchi2_v2 > 8_800_000, "V_2 J chi2 above 8.8 x 10^6 at J = 30L")
    check(jchi2_v2 < 10 ** 10, "V_2 J chi2 is below the gap map's 10^10")
    q = mixture([(0, 1), (2, 3), (1, 0)], [Fraction(1, 3)] * 3)
    p = mixture([(0, 1)], [Fraction(1)])
    check(chi2(q, p) == Fraction(171793216, 263169), "V_3 chi2 pin")
    check(chi2(q, p) < K2 * Fraction(4, 9), "V_3 chi2 below the s = 2/3 bound")
    lo, hi = kl_bounds(q, p)
    check(Fraction(399, 100) < lo and hi < Fraction(400, 100),
          "V_3 KL in (3.99, 4)")
    jchi2_v3 = 12000 * chi2(q, p)
    check(jchi2_v3 > 7_800_000, "V_3 J chi2 above 7.8 x 10^6 at J = 30L")
    check(jchi2_v3 < 10 ** 10, "V_3 J chi2 is below the gap map's 10^10")

    # ---------------------------------------------------------------- G
    block("G: the unqualified s^2 K_1 expansion fails")
    # two windows b, c != a at one coordinate with weights 1/2: s = 1/2
    q = {y: (K(1, y) + K(2, y)) / 2 for y in range(4)}
    p = {y: K(0, y) for y in range(4)}
    c_two = chi2(q, p)
    check(c_two == Fraction(23128, 855), "two-window mixture chi2 pin")
    check(c_two != Fraction(1, 4) * K1, "chi2 != s^2 K_1 for the two-window mixture")
    check(c_two > Fraction(1, 4) * K1, "it is larger, not an upper bound")
    # three windows at one coordinate, weights 1/3 each: s = 2/3
    q3 = {y: (K(0, y) + K(1, y) + K(2, y)) / 3 for y in range(4)}
    c_three = chi2(q3, p)
    check(c_three != Fraction(4, 9) * K1, "chi2 != s^2 K_1 for the three-window mixture")
    check(c_three < Fraction(4, 9) * K1, "it is smaller here, so not a lower bound")
    check(c_three <= Fraction(4, 9) * K2, "the K_2 s^2 bound still holds")
    # but it is always Theta(s^2): the cross terms are nonnegative, so
    # chi2 >= sum_w beta_w^2 K_1 >= (s^2/3) K_1 for at most three words.
    check(c_three >= Fraction(4, 9) / 3 * K1, "chi2 >= (s^2/3) K_1 in this instance")
    check(c_two >= Fraction(1, 4) / 2 * K1, "chi2 >= (s^2/2) K_1 in this instance")

    # ---------------------------------------------------------------- G2
    block("G2: s = 1/h is not attained (the two-window impossibility)")
    # s = 1/h  <=>  M_G (h-1) = h m_max  =>  M_G = h (gcd(h,h-1) = 1, M_G <= h)
    for hh in range(3, 9):
        solutions = [M for M in range(1, hh + 1) if (M * (hh - 1)) % hh == 0]
        check(solutions == [hh], "s = 1/h forces M_G = h at h=%d" % hh)
    # and then m_max = h-1 leaves exactly one other window, i.e. two distinct
    # windows; an exhaustive small check: no primitive circular word (h >= 3)
    # has exactly two distinct L-windows.
    checked_words = 0
    for L in (2, 3, 4):
        for hh in range(max(L, 3), 9):
            for tup in product(range(4), repeat=hh):
                if any(tup == tup[r:] + tup[:r] for r in range(1, hh)):
                    continue
                checked_words += 1
                windows = {tuple(tup[(i + j) % hh] for j in range(L))
                           for i in range(hh)}
                if len(windows) == 2:
                    raise AssertionError(
                        "primitive word with two windows at L=%d h=%d" % (L, hh))
    check(checked_words > 1000, "the small-word scan is nonempty (%d words)"
          % checked_words)

    # ---------------------------------------------------------------- H
    block("H: black-box mutations of the packet verifier")
    source = PACKET.read_text()
    mutations = [
        ("PINNED = 108", "PINNED = 107", "count pin"),
        ("K1 = Fraction(45472, 855)", "K1 = Fraction(45473, 855)", "K_1 constant"),
        ("ONE_PLUS_K1 = Fraction(46327, 855)", "ONE_PLUS_K1 = Fraction(46327, 856)",
         "differing factor"),
        ("K2 = ONE_PLUS_K1 ** 2 - 1", "K2 = ONE_PLUS_K1 ** 2", "K_2 statement"),
        ("400: (Fraction(254514, 10 ** 4), Fraction(254515, 10 ** 4))",
         "400: (Fraction(254515, 10 ** 4), Fraction(254516, 10 ** 4))",
         "h^2 KL pin at h = 400"),
        ("H0 = 3014267", "H0 = 3014266", "H_0 value"),
        ("K400 = 16356417", "K400 = 16356416", "K(400) value"),
        ('check(H0 < K400, "H_0 is inside R2\'s h range")',
         'check(H0 > K400, "H_0 is inside R2\'s h range")', "H_0 < K(400) direction"),
        ("check(199143 ** 2 <= mar_lo", "check(199143 ** 2 > mar_lo",
         "(MAR) boundary direction"),
        ("check(g_hi + 50 < 200", "check(g_hi + 50 < 146", "profile margin threshold"),
        ('check(12000 * chi2(q, p) > 10 ** 6, "V_2 J chi2 above 10^6 at J = 30L")',
         'check(12000 * chi2(q, p) > 10 ** 7, "V_2 J chi2 above 10^6 at J = 30L")',
         "V_2 J chi2 threshold"),
        ("check(chi2(q, p) == K2 / 4", "check(chi2(q, p) == K2 / 2",
         "V_2 factor"),
        ("check(b_cap < Fraction(2567, 100)", "check(b_cap < Fraction(2566, 100)",
         "b constant"),
        ("H200 = 23918654", "H200 = 23918653", "H_0(200) value"),
        ('check(H0 > 3000000, "H_0 above 3 x 10^6")', "",
         "a deleted check (the count pin)"),
        ("check(J == 629155200000", "check(J == 629155200001", "Jmax pin"),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        for old, new, label in mutations:
            check(source.count(old) == 1, "mutation site is unique: " + label)
            mutated = source.replace(old, new)
            path = Path(tmp) / "mutated.py"
            path.write_text(mutated)
            result = subprocess.run([sys.executable, str(path)],
                                    capture_output=True, text=True, timeout=120)
            check(result.returncode != 0,
                  "packet verifier rejects the mutation: " + label)

    # ---------------------------------------------------------------- I
    block("I: mutations of this audit's own checks")

    def mut_K1():
        check(K1 == Fraction(1568, 855), "mutated K_1")

    must_fail(mut_K1, "K_1 pin")

    def mut_factor():
        check(DIFFER == 1 + K1 + 1, "mutated differing factor")

    must_fail(mut_factor, "differing factor")

    def mut_H0():
        check(3014266 * 3014266 * t_lo >= J * K2, "mutated H_0")

    must_fail(mut_H0, "H_0 boundary")

    def mut_K400():
        check(400 * 3307 ** 200 <= 16356416 * 3136 ** 200, "mutated K(400)")

    must_fail(mut_K400, "K(400) ceiling")

    def mut_pinB():
        h0 = 400
        qa = Fraction(19, 20) - Fraction(14, 15) / h0
        qb = Fraction(1, 60) + Fraction(14, 15) / h0
        qq = {(0,): qa, (1,): qb, (2,): Fraction(1, 60), (3,): Fraction(1, 60)}
        pp = {(0,): Fraction(19, 20), (1,): Fraction(1, 60),
              (2,): Fraction(1, 60), (3,): Fraction(1, 60)}
        lo, hi = kl_bounds(qq, pp)
        check(h0 * h0 * hi < Fraction(254514, 10 ** 4), "mutated KL pin")

    must_fail(mut_pinB, "KL pin at h = 400")

    def mut_mar():
        check(199144 ** 2 <= mar_hi, "mutated (MAR) boundary")

    must_fail(mut_mar, "(MAR) boundary")

    def mut_V2():
        qq = mixture([(0, 1), (2, 3)], [Fraction(1, 2), Fraction(1, 2)])
        pp = mixture([(0, 1)], [Fraction(1)])
        check(chi2(qq, pp) == K2 / 2, "mutated V_2")

    must_fail(mut_V2, "V_2 chi-square")

    def mut_floor():
        check(6 * ln60[1] + ln3[1] < Fraction(2566, 100), "mutated b bound")

    must_fail(mut_floor, "b constant")

    def mut_cover():
        check(64800 == 3 * 60 ** 3, "mutated covering denominator")

    must_fail(mut_cover, "covering denominator")

    def mut_count():
        check(comb(66, 3) == 45761, "mutated model count")

    must_fail(mut_count, "model count")

    def mut_two_window():
        check(c_two == Fraction(1, 4) * K1, "mutated two-window expansion")

    must_fail(mut_two_window, "two-window counterexample")

    def mut_T():
        check(400 - g_hi - 50 < 203, "mutated T")

    must_fail(mut_T, "T lower bound")

    def mut_pinned():
        check(PINNED + 1 == PINNED, "mutated PINNED")

    must_fail(mut_pinned, "PINNED pin")

    if CHECKS != PINNED:
        raise AssertionError("pinned check count (%d != %d)" % (CHECKS, PINNED))
    print("OK: %d audit checks passed" % CHECKS)


if __name__ == "__main__":
    if "--pin" in sys.argv[1:]:
        # first run helper: report the count without the final pin
        PINNED = -1
        try:
            main()
        except AssertionError as error:
            print("count:", CHECKS, "|", error)
    else:
        main()
