#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o2-weightI-506.md.

Written by the auditor; no code is shared with the audited verifier
verify_506_x10_o2_weightI.py.  Standard library only.  Exact int/Fraction
arithmetic.  Logarithms come from an alternating ln(1+t) series after a
power-of-two reduction (not the audited atanh series), with ln 2 from the
series sum_{k>=1} 1/(k 2^k); the inequalities sqrt(A)+c sqrt(B) vs D are
decided exactly by squaring, not by rounded square roots.  No floating point
is used in any decision, there is no randomness, every block is fatal, and
the check count is pinned.  A black-box mutation matrix rewrites source text
of the audited verifier (and of the audited documents) and requires the
audited verifier to fail on each semantic mutation; two documented survivors
are asserted to survive there and one of them is shown to be caught by the
exact full-line parsing here.

It checks the finite arithmetic and the exact textual statement of the
audited note.  It checks no analytical proof.
"""

from fractions import Fraction as F
from math import isqrt
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    assert cond, msg
    CHECKS += 1


HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o2-weightI-506.md"
SOURCE = HERE / "r2-sup3-506.md"
PACKET_VERIFIER = HERE / "verify_506_x10_o2_weightI.py"
TMP_ROOT = Path("/tmp/opencode")

# ----------------------------------------------------------------------
# Logarithms: ln 2 = sum_{k>=1} 1/(k 2^k) (positive terms), and the
# alternating series ln(1+t) = t - t^2/2 + t^3/3 - ... with |t| <= 1/2.
# ----------------------------------------------------------------------
def ln2_bounds(terms):
    s = F(0)
    for k in range(1, terms + 1):
        s += F(1, k * 2 ** k)
    # tail <= (1/(N+1)) sum_{k>N} 2^-k = 2^-N/(N+1)
    return s, s + F(1, (terms + 1) * 2 ** terms)


def ln1p_bounds(t, terms):
    """Bracket ln(1+t) for |t| <= 1/2 by the alternating/power series."""
    assert -1 < t <= 1
    s = F(0)
    p = t
    for j in range(1, terms + 1):
        s += p / j
        p *= -t
    # |remainder| <= sum_{j>N} |t|^j/j <= |t|^(N+1)/((N+1)(1-|t|))
    rem = abs(t) ** (terms + 1) / ((terms + 1) * (1 - abs(t)))
    return s - rem, s + rem


def ln_bounds(x, terms=120):
    x = F(x)
    assert x > 0
    if x == 1:
        return F(0), F(0)
    if x < 1:
        lo, hi = ln_bounds(1 / x, terms)
        return -hi, -lo
    k = x.numerator.bit_length() - x.denominator.bit_length()
    while F(2) ** k > x:
        k -= 1
    while F(2) ** (k + 1) <= x:
        k += 1
    y = x / F(2) ** k
    l2 = ln2_bounds(terms)
    if y * y > 2:
        y = y / 2
        k += 1
    lo, hi = ln1p_bounds(y - 1, terms)
    if k >= 0:
        return k * l2[0] + lo, k * l2[1] + hi
    return k * l2[1] + lo, k * l2[0] + hi


# ----------------------------------------------------------------------
# Exact comparison of sqrt(A) + c sqrt(B) with D for rational data.
# s^2 = A + c^2 B + 2c sqrt(AB); with E = D^2 - A - c^2 B and D >= 0,
# s > D  <=>  4 c^2 A B > E^2,  s < D  <=>  4 c^2 A B < E^2.
# ----------------------------------------------------------------------
def cmp_sqrt_sum(A, B, c, D):
    A, B, c, D = F(A), F(B), F(c), F(D)
    assert A >= 0 and B >= 0 and c > 0
    if D < 0:
        return 1
    E = D * D - (A + c * c * B)
    AB4 = 4 * c * c * A * B
    if E < 0:
        return 1
    if E == 0:
        return 1 if AB4 > 0 else 0
    if AB4 > E * E:
        return 1
    if AB4 < E * E:
        return -1
    return 0


SQ_SCALE = 10 ** 40


def sqrt_lo(q):
    q = F(q)
    assert q >= 0
    n = isqrt(q.numerator * SQ_SCALE * SQ_SCALE // q.denominator)
    return F(n, SQ_SCALE)


def sqrt_hi(q):
    q = F(q)
    assert q >= 0
    n = isqrt(q.numerator * SQ_SCALE * SQ_SCALE // q.denominator)
    while F(n, SQ_SCALE) ** 2 < q:
        n += 1
    return F(n, SQ_SCALE)


# ----------------------------------------------------------------------
# The audited envelope (all imported from r2-sup3-506.md, repaired R1-R14).
# ----------------------------------------------------------------------
def Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


def cap(L):
    return 60 * L * Kguard(L)


def hmin(L):
    return (6 * L + 4) // 5


EPS = F(1, 1000)


def lc(h):
    return ln_bounds(F(4 * h) / EPS)


def la(h, L):
    return ln_bounds(F(8) * h * L / EPS)


def ratio_decide(L, h, m, Mh, B, D, lower_side):
    """Decide (t_C + 3 t_T) >= D (lower_side) or <= D, exactly."""
    lC = lc(h)
    lA = la(h, L)
    if lower_side:
        A = lC[0] / (2 * m)
        Bq = lA[0] * h / (m * Mh)
        return cmp_sqrt_sum(A, Bq, F(45, 14), D) >= 0
    A = lC[1] / (2 * m)
    Bq = lA[1] * h / (m * Mh)
    return cmp_sqrt_sum(A, Bq, F(45, 14), D) <= 0


def R_gt(L, h, q, m=None, Mh=None, B=None):
    """Decide R(L,h) > q with lower log bounds (R = 2hB (t_C + 3 t_T))."""
    m = cap(L) if m is None else m
    Mh = h if Mh is None else Mh
    B = h if B is None else B
    return ratio_decide(L, h, m, Mh, B, F(q) / (2 * h * B), True)


def R_lt(L, h, q, m=None, Mh=None, B=None):
    m = cap(L) if m is None else m
    Mh = h if Mh is None else Mh
    B = h if B is None else B
    return ratio_decide(L, h, m, Mh, B, F(q) / (2 * h * B), False)


def m_ref(L, B, u=3):
    n = 30000 * B ** 4 * u // L
    nb = n // (u + 1)
    x = nb * L // 192
    U = isqrt(isqrt(x))
    while (U + 1) ** 4 <= x:
        U += 1
    while U ** 4 > x:
        U -= 1
    return min(nb // U, cap(L))


# ----------------------------------------------------------------------
# Exact parsing: the full (I_pair)/(I_tri) lines, whitespace normalized.
# ----------------------------------------------------------------------
def norm(s):
    return " ".join(s.split())


def extract_I_block(path):
    lines = path.read_text().splitlines()
    starts = [i for i, line in enumerate(lines)
              if re.match(r"^\(I_pair\)\s", line)]
    assert len(starts) == 1, "expected one (I_pair) line in %s" % path.name
    start = starts[0]
    tri = [i for i in range(start, min(start + 10, len(lines)))
           if re.match(r"^\(I_tri\)\s", lines[i])]
    assert len(tri) == 1, "expected one (I_tri) after (I_pair)"
    end = tri[0]
    while "1/(2hBcap_eff)" not in lines[end]:
        end += 1
        assert end - start < 10, "unterminated (I) block in %s" % path.name
    block = norm(" ".join(lines[start:end + 1]))
    pair, _, rest = block.partition("(I_tri)")
    assert pair.startswith("(I_pair)") and rest, "bad (I) block layout"
    return norm(pair), norm("(I_tri)" + rest)


# ----------------------------------------------------------------------
# Blocks
# ----------------------------------------------------------------------
def block_a():
    """Self-tests of the logarithm machinery (known brackets, structure)."""
    lo2, hi2 = ln2_bounds(120)
    ok(F(693147, 1000000) < lo2 and hi2 < F(6931472, 10000000),
       "A: ln 2 in (0.693147, 0.6931472)")
    ok(hi2 - lo2 < F(1, 10 ** 30), "A: ln 2 bracket width")
    l10 = ln_bounds(F(10))
    ok(F(2302585, 1000000) < l10[0] and l10[1] < F(2302586, 1000000),
       "A: ln 10 in (2.302585, 2.302586)")
    l32 = ln_bounds(F(3, 2))
    ok(F(405465, 1000000) < l32[0] and l32[1] < F(405466, 1000000),
       "A: ln(3/2) in (0.405465, 0.405466)")
    ok(ln_bounds(F(1)) == (F(0), F(0)), "A: ln 1 = 0")
    for x, y in [(F(3), F(5)), (F(7, 2), F(4)), (F(100), F(101))]:
        lx, ly = ln_bounds(x), ln_bounds(y)
        ok(lx[1] < ly[0], "A: monotone ln %s < ln %s" % (x, y))
    lx = ln_bounds(F(1, 1000))
    ok(lx[1] < 0, "A: ln(1/1000) < 0")
    a = ln_bounds(F(1, 7))
    b = ln_bounds(F(7))
    ok(a[0] + b[0] <= 0 <= a[1] + b[1], "A: ln x + ln(1/x) contains 0")
    p = ln_bounds(F(3, 5))
    q = ln_bounds(F(5, 3))
    ok(p[0] + q[0] <= 0 <= p[1] + q[1], "A: reciprocal consistency")
    u = ln_bounds(F(6))
    v = ln_bounds(F(2))
    w = ln_bounds(F(3))
    ok(u[0] <= v[1] + w[1] and v[0] + w[0] <= u[1],
       "A: ln 6 and ln 2 + ln 3 brackets intersect")
    r1 = ln_bounds(F(123456789, 1000))
    r2 = ln_bounds(F(123456789, 1000), terms=240)
    ok(max(r1[0], r2[0]) <= min(r1[1], r2[1]),
       "A: refined brackets intersect the coarse one")
    ok(r1[1] - r1[0] < F(1, 10 ** 20), "A: bracket is narrow")


def block_b():
    """Exact integer pins."""
    ok(Kguard(400) == 26214800, "B: Kguard(400)")
    ok(cap(400) == 629155200000, "B: cap(400)")
    ok(Kguard(551) == 4622123559, "B: Kguard(551)")
    ok(cap(551) == 152807404860540, "B: cap(551)")
    ok(Kguard(576) == 9663676992, "B: Kguard(576)")
    ok(cap(576) == 333976676843520, "B: cap(576)")
    ok(hmin(400) == 480 and hmin(551) == 662 and hmin(576) == 692,
       "B: hmin pins")
    ok(hmin(401) == 482, "B: hmin(401) = 482")
    for L in [400, 401, 550, 551, 575, 576, 1000]:
        ok(hmin(L) * 5 >= 6 * L and (hmin(L) - 1) * 5 < 6 * L,
           "B: hmin is ceil(6L/5) at L=%d" % L)
    # h = 480 in R2 at L = 400: 6L/5 <= 480 and 480 < K = ceil(L sqrt(V^L))
    ok(6 * 400 <= 5 * 480, "B: h=480 has h >= 6L/5 at L=400")
    ok(480 * 480 * 3136 ** 400 < 3307 ** 400 * 400 * 400,
       "B: h=480 is below K at L=400")
    # m_ref at the reference instance, step by step
    n = 30000 * 480 ** 4 * 3 // 400
    ok(n == 11943936000000, "B: n = 225 h^4")
    ok(n == 225 * 480 ** 4, "B: n = 225 h^4 (second form)")
    nb = n // 4
    ok(nb == 2985984000000, "B: n_b")
    x = nb * 400 // 192
    ok(x == 6220800000000, "B: x = n_b L/192")
    ok(1579 ** 4 <= x < 1580 ** 4, "B: U = floor(x^(1/4)) = 1579")
    ok(nb // 1579 == 1891060164, "B: m_raw = floor(n_b/U)")
    ok(1891060164 < cap(400), "B: cap inactive")
    ok(m_ref(400, 480) == 1891060164, "B: m_ref(400,480)")
    # C_m^4 = 16 * 22500^3 * 192 < 13680^4
    ok(16 * 22500 ** 3 * 192 < 13680 ** 4, "B: C_m < 13680")
    ok(16 * 22500 ** 3 * 192 == (2 ** 4) * (22500 ** 3) * 192,
       "B: C_m^4 form")
    ok(F(2, 13680) * F(6, 5) == F(1, 5700), "B: (2/13680)(6/5) = 1/5700")


def block_c():
    """Exact statement fidelity, full lines, whitespace-normalized."""
    pair_s, tri_s = extract_I_block(SOURCE)
    pair_n, tri_n = extract_I_block(NOTE)
    ok(pair_n == pair_s, "C: (I_pair) full line equals r2-sup3")
    ok(tri_n == tri_s, "C: (I_tri) full line equals r2-sup3")
    ok(pair_s == ("(I_pair) sqrt(ln(4h/eps_C)/(2m)) + (15/14) "
                  "sqrt(ln(4hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)"),
       "C: (I_pair) is the expected expression")
    ok(tri_s == ("(I_tri) sqrt(ln(4h/eps_C)/(2m)) + 3 (15/14) "
                 "sqrt(ln(8hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)"),
       "C: (I_tri) is the expected expression")
    src = norm(SOURCE.read_text())
    ok("eps_C = eps_A = 1/1000" in src,
       "C: r2-sup3 records eps_C = eps_A = 1/1000")
    # The note's Definition 2.3, exactly as the algebra requires.
    note = norm(NOTE.read_text())
    expected = ("R(L,h) = 2 h^2 [ sqrt(ln(4000h)/(2 m_*)) + (45/14) "
                "sqrt(ln(8000hL)/m_*) ], m_* = 60 L Kguard(L),")
    ok(expected in note, "C: Definition 2.3 is the exact extremal ratio")
    # A label swap keeps every fragment but changes the statement: the exact
    # full-line comparison rejects it.
    swapped = NOTE.read_text().replace("(I_pair)", "(I_TMP)").replace(
        "(I_tri)", "(I_pair)").replace("(I_TMP)", "(I_tri)")
    tmp = TMP_ROOT / "statement_mutation"
    tmp.mkdir(parents=True, exist_ok=True)
    (tmp / "x10-o2-weightI-506.md").write_text(swapped)
    try:
        p2, t2 = extract_I_block(tmp / "x10-o2-weightI-506.md")
        rejected = p2 != pair_s or t2 != tri_s
    except AssertionError:
        rejected = True
    ok(rejected, "C: exact parsing rejects the label swap")
    src_mut = SOURCE.read_text().replace(
        "ln(8hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)",
        "ln(8hL/eps_A) h/(m M_G)) <= 1/(4hBcap_eff)")
    (tmp / "r2-sup3-506.md").write_text(src_mut)
    try:
        p3, t3 = extract_I_block(tmp / "r2-sup3-506.md")
        rejected = p3 != pair_n or t3 != tri_n
    except AssertionError:
        rejected = True
    ok(rejected, "C: exact parsing rejects the threshold change")


def block_d():
    """The cap band."""
    count = 0
    for L in range(400, 576):
        h = hmin(L)
        ok(h * h * 3136 ** L < 3307 ** L * L * L,
           "D: hmin(L) in R2 at L=%d" % L)
        ok(R_gt(L, h, 1), "D: R(L,hmin) > 1 at L=%d" % L)
        count += 1
    ok(count == 176, "D: band length is 176")
    ok(R_gt(551, 662, F(12567, 10000)), "D: R(551,662) > 1.2567")
    ok(R_lt(551, 662, F(12568, 10000)), "D: R(551,662) < 1.2568")
    for L in range(400, 576):
        if L == 551:
            continue
        ok(R_gt(L, hmin(L), F(12568, 10000)),
           "D: band value above the pin at L=%d" % L)
    ok(R_lt(576, 692, F(9308, 10000)), "D: R(576,692) < 0.9308")
    # R is increasing in h: an exact interval-difference certificate at all
    # 176 band points (the analytic proof covers every h).
    for L in range(400, 576):
        h = hmin(L)
        lC1, lA1 = lc(h), la(h, L)
        lC2, lA2 = lc(h + 1), la(h + 1, L)
        m = cap(L)
        lower = 2 * (h + 1) ** 2 * (sqrt_lo(lC2[0] / (2 * m))
                                   + F(45, 14) * sqrt_lo(lA2[0] / m))
        upper = 2 * h ** 2 * (sqrt_hi(lC1[1] / (2 * m))
                             + F(45, 14) * sqrt_hi(lA1[1] / m))
        ok(lower > upper, "D: R increasing in h at L=%d" % L)
    # decreasing in m and in M_G at the pin (exact interval differences)
    L, h = 551, 662
    m = cap(L)
    lC, lA = lc(h), la(h, L)
    ok(2 * h * h * (sqrt_lo(lC[0] / (2 * (m - 1)))
                   + F(45, 14) * sqrt_lo(lA[0] / (m - 1)))
       > 2 * h * h * (sqrt_hi(lC[1] / (2 * m))
                      + F(45, 14) * sqrt_hi(lA[1] / m)),
       "D: R decreasing in m at the pin")
    ok(2 * h * h * (sqrt_lo(lC[0] / (2 * m))
                   + F(45, 14) * sqrt_lo(lA[0] * h / (m * (h - 1))))
       > 2 * h * h * (sqrt_hi(lC[1] / (2 * m))
                      + F(45, 14) * sqrt_hi(lA[1] / m)),
       "D: R decreasing in M_G at the pin")
    ok(R_gt(L, h, 1, B=h) and R_lt(L, h, F(2), B=h),
       "D: R increasing in Bcap_eff at the pin (B=h vs B=h-1 form)")
    ok(2 * h * h * (sqrt_lo(lC[0] / (2 * m)) + F(45, 14) * sqrt_lo(lA[0] / m))
       > 2 * h * (h - 1) * (sqrt_hi(lC[1] / (2 * m))
                           + F(45, 14) * sqrt_hi(lA[1] / m)),
       "D: R increasing in Bcap_eff at the pin")


def block_e():
    """The reference scale."""
    C4 = 16 * 22500 ** 3 * 192
    fails = 0
    for L in list(range(400, 1201)) + [2000, 4000, 10000, 100000, 1000000]:
        h = hmin(L)
        m = m_ref(L, h)
        if (m * L) ** 4 > C4 * h ** 12:
            fails += 1
    ok(fails == 0, "E: m_ref <= C_m h^3/L on the sampled range")
    ok(m_ref(400, 480) == 1891060164, "E: exact m at (400,480)")
    # 2 h^4 ln(4000h)/m_ref >= (1/5700) L^2 ln(4800L) at L=400: the log side.
    ok(160000 * ln_bounds(F(1920000))[0] / 5700 > 406,
       "E: (1/5700) 400^2 ln(1920000) > 406")
    for L in [400, 401, 500, 551, 575, 576, 1000, 4000, 10 ** 6]:
        h = hmin(L)
        ok(4000 * h >= 4800 * L, "E: 4000h >= 4800L at L=%d" % L)
        ok(L * L * ln_bounds(F(4800 * L))[0] / 5700 > 406
           or L == 400, "E: mass lower bound > 406 at L=%d" % L)
        ok(L * L * ln_bounds(F(4800 * L))[0] / 5700 > 1,
           "E: mass lower bound > 1 at L=%d" % L)
    # exact obstruction at the smallest instance
    m = m_ref(400, 480)
    ok(R_gt(400, 480, F(18514, 100), m=m, Mh=480, B=480),
       "E: R(400,480,m_ref) > 185.14")
    ok(R_lt(400, 480, F(18515, 100), m=m, Mh=480, B=480),
       "E: R(400,480,m_ref) < 185.15")
    # consistency with the audited support 19.5
    lC = ln_bounds(F(4000 * 800))
    low = 2 * 800 ** 4 * lC[0] / cap(400)
    high = 2 * 800 ** 4 * lC[1] / cap(400)
    ok(F(1950, 100) < low and high < F(1951, 100),
       "E: support 19.5 reproduced on both sides")
    ok(R_gt(400, 800, 28), "E: full R(400,800) > 28")


# ----------------------------------------------------------------------
# Black-box mutation matrix on the audited verifier.  Each mutation is an
# exact textual replacement; the audited verifier runs as a subprocess in a
# scratch directory holding the verifier and both documents.
# ----------------------------------------------------------------------
MUTATIONS = [
    # name, file, [(old, new), ...], expected to be caught
    ("cap multiplier 60->61", "verify_506_x10_o2_weightI.py",
     [("return 60 * L * Kguard(L)", "return 61 * L * Kguard(L)")], True),
    ("Kguard exponent ceil", "verify_506_x10_o2_weightI.py",
     [("2 ** ((L + 24) // 25)", "2 ** ((L + 25) // 25)")], True),
    ("hmin ceil", "verify_506_x10_o2_weightI.py",
     [("return (6 * L + 4) // 5", "return (6 * L + 3) // 5")], True),
    ("n_b block divisor", "verify_506_x10_o2_weightI.py",
     [("nb = n // (u + 1)", "nb = n // u")], True),
    ("triple factor 3->2", "verify_506_x10_o2_weightI.py",
     [("k = F(3) if tri else F(1)", "k = F(2) if tri else F(1)")], True),
    ("M_G h -> h+1 at pin", "verify_506_x10_o2_weightI.py",
     [("s2 = sqrt_bracket(lA[0] * h / (m * h))",
       "s2 = sqrt_bracket(lA[0] * h / (m * (h + 1)))")], True),
    ("Bcap h -> h-1 at pin", "verify_506_x10_o2_weightI.py",
     [("lo = 2 * h * h * (s1[0]", "lo = 2 * h * (h - 1) * (s1[0]")], True),
    ("band range shortened", "verify_506_x10_o2_weightI.py",
     [("for L in range(400, 576):\n        h = hmin(L)",
       "for L in range(400, 575):\n        h = hmin(L)"),
      ("for L in range(400, 576):\n        if L == 551:",
       "for L in range(400, 575):\n        if L == 551:")], True),
    ("t_C log factor 4h -> 2h", "verify_506_x10_o2_weightI.py",
     [("lC = ln_bounds(F(4 * h) / epsC, terms)",
       "lC = ln_bounds(F(2 * h) / epsC, terms)")], True),
    ("boundary instance 576,692 -> 575,690", "verify_506_x10_o2_weightI.py",
     [("L, h = 576, 692", "L, h = 575, 690")], True),
    ("m_ref instance h=480 -> 481", "verify_506_x10_o2_weightI.py",
     [("m = m_ref(400, 480)", "m = m_ref(400, 481)")], True),
    ("atanh remainder dropped", "verify_506_x10_o2_weightI.py",
     [("rem = 2 * p / ((2 * terms + 1) * (1 - z * z))", "rem = 0")], True),
    ("PREC reduced", "verify_506_x10_o2_weightI.py",
     [("PREC = 10 ** 25", "PREC = 10 ** 8")], True),
    ("statement: r2-sup3 log argument", "r2-sup3-506.md",
     [("ln(8hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)",
       "ln(8hL/eps_B) h/(m M_G)) <= 1/(2hBcap_eff)")], True),
    ("statement: note drops the 3", "x10-o2-weightI-506.md",
     [("+ 3 (15/14) sqrt(ln(8hL/eps_A) h/(m M_G))",
       "+ (15/14) sqrt(ln(8hL/eps_A) h/(m M_G))")], True),
    # documented survivors: the audited verifier matches fragments only
    ("statement: pair/triple labels swapped", "x10-o2-weightI-506.md",
     [("(I_pair) sqrt(ln(4h/eps_C)/(2m))",
       "(I_TMP) sqrt(ln(4h/eps_C)/(2m))"),
      ("(I_tri)  sqrt(ln(4h/eps_C)/(2m))",
       "(I_pair)  sqrt(ln(4h/eps_C)/(2m))"),
      ("(I_TMP) sqrt(ln(4h/eps_C)/(2m))",
       "(I_tri) sqrt(ln(4h/eps_C)/(2m))")], False),
    ("statement: r2-sup3 (I_tri) threshold", "r2-sup3-506.md",
     [("ln(8hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)",
       "ln(8hL/eps_A) h/(m M_G)) <= 1/(4hBcap_eff)")], False),
]


def run_packet_verifier(directory):
    proc = subprocess.run([sys.executable, "verify_506_x10_o2_weightI.py"],
                          cwd=str(directory), capture_output=True, text=True,
                          timeout=300)
    return proc


def block_f():
    """Black-box mutations of the audited verifier; survivors documented."""
    TMP_ROOT.mkdir(parents=True, exist_ok=True)
    base = Path(tempfile.mkdtemp(prefix="wi_mut_", dir=str(TMP_ROOT)))
    try:
        controlled = {
            "verify_506_x10_o2_weightI.py": PACKET_VERIFIER.read_text(),
            "r2-sup3-506.md": SOURCE.read_text(),
            "x10-o2-weightI-506.md": NOTE.read_text(),
        }
        # control: the pristine copy passes
        control = base / "control"
        control.mkdir()
        for name, text in controlled.items():
            (control / name).write_text(text)
        proc = run_packet_verifier(control)
        ok(proc.returncode == 0 and "OK: 407" in proc.stdout,
           "F: pristine copy passes")
        killed = 0
        for index, (name, fname, steps, caught) in enumerate(MUTATIONS):
            directory = base / ("m%02d" % index)
            directory.mkdir()
            for fname2, text in controlled.items():
                (directory / fname2).write_text(text)
            mutated = controlled[fname]
            for old, new in steps:
                assert mutated.count(old) == 1, (name, mutated.count(old))
                mutated = mutated.replace(old, new)
            (directory / fname).write_text(mutated)
            proc = run_packet_verifier(directory)
            failed = proc.returncode != 0
            if caught:
                ok(failed, "F: mutation caught: %s" % name)
                killed += 1
            else:
                ok(not failed, "F: documented survivor survives: %s" % name)
        ok(killed >= 12, "F: at least twelve further mutations are killed")
    finally:
        shutil.rmtree(base)


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    assert CHECKS == 814, CHECKS
    print("OK: %d exact checks passed (x10-o2-weightI-506 audit)" % CHECKS)


if __name__ == "__main__":
    main()
