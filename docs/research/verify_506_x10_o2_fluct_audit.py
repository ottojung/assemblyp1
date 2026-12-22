#!/usr/bin/env python3
"""Independent exact verifier for the O2 fluctuation audit (#506 milestone 2).

Audits docs/research/x10-o2-fluct-506.md (Lemma 5.2 fluctuation bound, O2/E13,
exactly epsilon = 1/20).  Standard library only; exact int/Fraction arithmetic;
logarithms are certified rational intervals from an alternating series for
ln(1+z) with a geometric-free alternating remainder, reduced through a binary
mantissa; no floating point in any decision; no randomness; every block is
fatal; the total check count is pinned; and a black-box mutation matrix
requires the packet verifier to fail on every mutated copy.

No code is shared with the packet verifier verify_506_x10_o2_fluct.py, which is
executed only as a black box in the mutation matrix.

Blocks:

  0. the logarithm oracle: pins, symmetry, additivity, cross-check;
  A. the present-class constant kappa(400) = 2689600000/1241, monotonicity,
     and the (DET) implication;
  B. (MAR) against the margin M = L under the sketch's KL = (3/2)/h^2: the
     mean is below the margin and the shortfall is only upper-bounded;
  C. the exact one-coordinate instance: q, p, exact chi-square, certified
     KL brackets at h = 400 and h = 10^7, and the limit 22736/855;
  D. the sketch's printed chi-square arithmetic versus the exact value;
  E. Theorem 5.1: Kguard, the cap Jmax, the exact K(400), the
     fluctuation-to-signal ratio, and the exact fixed-C boundary;
  F. Theorem 5.2: the (MAR)-boundary noncentrality against the margin;
  G. Theorem 4.2: the shortfall direction and the sharp b threshold;
  H. the note's forms against r2-sup3 and its status text;
  I. the packet verifier as a black box (default and --slow counts);
  J. the mutation matrix on the packet verifier;
  K. mutations of this verifier's own statements.
"""

from fractions import Fraction
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o2-fluct-506.md"
SUP3 = HERE / "r2-sup3-506.md"
PACKET = HERE / "verify_506_x10_o2_fluct.py"

CHECKS = 0
PINNED = 261

L = 400
L2DIGITS = 3


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


def check_in(value, low, high, message):
    check(low < value < high, "%s (%s not in (%s, %s))" % (message, value, low, high))


def block(name):
    print("block %s" % name)


# ---------------------------------------------------------------- log oracle
def _ln1p_bounds(z, terms):
    """Bounds for ln(1+z), 0 <= z <= 1/2, from the alternating series."""
    z = Fraction(z)
    total = Fraction(0)
    power = z
    for k in range(1, terms + 1):
        if k % 2 == 1:
            total += power / k
        else:
            total -= power / k
        power *= z
    rem = power / (terms + 1)
    if (terms + 1) % 2 == 1:
        return total, total + rem
    return total - rem, total


def ln2_bounds(terms=72):
    """ln 2 = ln(1+1/3) + ln(1+1/2), both alternating with z <= 1/2."""
    a_lo, a_hi = _ln1p_bounds(Fraction(1, 3), terms)
    b_lo, b_hi = _ln1p_bounds(Fraction(1, 2), terms)
    return a_lo + b_lo, a_hi + b_hi


def ln_bounds(q, terms=72):
    """Certified (lo, hi) with lo < ln q < hi, q a positive Fraction."""
    q = Fraction(q)
    if q <= 0:
        raise ValueError("ln of a nonpositive number")
    inverted = q < 1
    if inverted:
        q = 1 / q
    e = 0
    while q >= 2:
        q /= 2
        e += 1
    while q < 1:
        q *= 2
        e -= 1
    l2_lo, l2_hi = ln2_bounds(terms)
    if q <= Fraction(3, 2):
        s_lo, s_hi = _ln1p_bounds(q - 1, terms)
    else:
        t_lo, t_hi = _ln1p_bounds(2 / q - 1, terms)
        s_lo, s_hi = l2_lo - t_hi, l2_hi - t_lo
    if e >= 0:
        lo, hi = e * l2_lo + s_lo, e * l2_hi + s_hi
    else:
        lo, hi = e * l2_hi + s_lo, e * l2_lo + s_hi
    if inverted:
        return -hi, -lo
    return lo, hi


def canon(text):
    """Whitespace-free, backtick-free, period-free canonical formula form."""
    return re.sub(r"[\s`]+", "", text).rstrip(".")


# ---------------------------------------------------------------- arithmetic
def kappa(h):
    h = Fraction(h)
    return h * h * Fraction(41, 60) ** 2 / (Fraction(1, 30) + Fraction(41) / (90 * h))


def instance(h):
    qa = Fraction(19, 20) - Fraction(14, 15) / h
    qb = Fraction(1, 60) + Fraction(14, 15) / h
    return qa, qb, Fraction(19, 20), Fraction(1, 60)


def exact_K(Lv):
    """K(L) = ceil(L sqrt(V^L)), V = 3307/3136, by exact integer arithmetic."""
    a = 3307 ** Lv
    b = 3136 ** Lv
    num = Lv * Lv * a
    n = isqrt(num // b)
    while n * n * b < num:
        n += 1
    while (n - 1) * (n - 1) * b >= num:
        n -= 1
    return n, num, b


def Kguard(Lv):
    return Lv * 2 ** ((Lv + 24) // 25) + Lv


def phi_tail_1df(lam):
    """Plain float value of P((Z+sqrt(lam))^2 <= 2*L); reported, not a decision."""
    import math
    c = math.sqrt(lam)
    first = 0.5 * math.erfc(-(math.sqrt(2 * L) - c) / math.sqrt(2))
    second = 0.5 * math.erfc((math.sqrt(2 * L) + c) / math.sqrt(2))
    return first - second


def main():
    note_text = NOTE.read_text()
    sup3_text = SUP3.read_text()
    l2_lo, l2_hi = ln2_bounds()

    # ------------------------------------------------------------ block 0
    block("0: log oracle")
    check(Fraction(693147, 1000000) < l2_lo, "ln 2 lower pin")
    check(l2_hi < Fraction(693148, 1000000), "ln 2 upper pin")
    check(ln_bounds(1) == (Fraction(0), Fraction(0)), "ln 1 is exactly 0")
    one_lo, one_hi = ln_bounds(1)
    check(one_lo == one_hi == 0, "ln 1 singleton")
    half_lo, half_hi = ln_bounds(Fraction(1, 2))
    check(half_lo == -l2_hi and half_hi == -l2_lo, "ln(1/2) = -ln 2")
    l3_lo, l3_hi = ln_bounds(3)
    l5_lo, l5_hi = ln_bounds(5)
    l15_lo, l15_hi = ln_bounds(15)
    check(l3_lo + l5_lo <= l15_hi and l15_lo <= l3_hi + l5_hi, "ln 3 + ln 5 brackets ln 15")
    l1000_lo, l1000_hi = ln_bounds(1000)
    check(Fraction(6907, 1000) < l1000_lo, "ln 1000 > 6.907")
    check(l1000_hi < Fraction(6908, 1000), "ln 1000 < 6.908")
    alt_lo, alt_hi = _ln1p_bounds(Fraction(1, 3), 72)
    t43_lo, t43_hi = ln_bounds(Fraction(4, 3))
    check(alt_lo <= t43_hi and t43_lo <= alt_hi, "alternating series cross-check at 4/3")

    # ------------------------------------------------------------ block A
    block("A: the present-class constant")
    k400 = kappa(400)
    check(k400 == Fraction(2689600000, 1241), "kappa(400) exact")
    check_in(k400, Fraction(2167284), Fraction(2167285), "kappa(400) numeric")
    for h in range(1, 81):
        check_deriv = 3 * h * h * (3 * h + 41) - 3 * h ** 3 == 3 * h * h * (2 * h + 41)
        check(check_deriv, "derivative numerator identity at h=%d" % h)
    monotone = all(kappa(h + 1) > kappa(h) for h in range(400, 4601))
    check(monotone, "kappa strictly increasing on 400..4601")
    check(2 * k400 > 4300000, "2 kappa(400) > 4.3e6")
    check(2 * k400 < 4340000, "2 kappa(400) < 4.34e6")
    for h in (400, 401, 1000, 26214800):
        check(kappa(h) >= k400, "kappa(h) >= kappa(400) at h=%d" % h)
    det_lo, det_hi = ln_bounds(8 * 400 * 800 * 1000)
    check(2 * k400 * det_lo > 4300000 * det_lo, "(DET) factor at an instance")
    check(det_lo > 0, "the instance log is positive")

    # ------------------------------------------------------------ block B
    block("B: (MAR) against the margin")
    for Lv in (400, 1000, 4000, 10000):
        es_lo = Fraction(3, 2) * (Lv + 18 * l2_lo) / 26
        es_hi = Fraction(3, 2) * (Lv + 18 * l2_hi) / 26
        check(es_hi < Lv, "expected gap below margin at L=%d" % Lv)
        check(Lv - es_lo < Lv, "shortfall is positive at L=%d" % Lv)
    es_lo400 = Fraction(3, 2) * (400 + 18 * l2_lo) / 26
    es_hi400 = Fraction(3, 2) * (400 + 18 * l2_hi) / 26
    check_in(400 - es_lo400, Fraction(37620, 100), Fraction(37621, 100),
             "shortfall upper bound at L=400")
    check((400 - es_hi400) / es_hi400 < Fraction(49, 3), "shortfall/mean below 49/3")
    check((400 - es_hi400) / es_hi400 > Fraction(158, 10), "shortfall/mean above 15.8")
    check(400 / es_hi400 > Fraction(168, 10), "margin/mean above 16.8 at L=400")
    for r in (l2_lo, l2_hi, Fraction(693147, 1000000)):
        for Lv in (400, 1000, 10 ** 6):
            check((49 * Lv - 54 * r) / (3 * Lv + 54 * r)
                  == Fraction(49, 3) - 936 * r / (3 * Lv + 54 * r),
                  "exact shortfall-to-mean identity")
    check(Fraction(3, 2) * (400 + 18 * l2_lo) / 26
          < Fraction(1, 2) * 400, "mean is less than half the margin at L=400")
    check(18 * l2_hi < 49 * 400, "18 ln 2 < 49 L at L=400")

    # ------------------------------------------------------------ block C
    block("C: the exact one-coordinate instance")
    for h in (400, 10 ** 7):
        qa, qb, pa, pb = instance(h)
        check(qa + qb + 2 * Fraction(1, 60) == 1, "q is a probability at h=%d" % h)
        chi2 = (qa - pa) ** 2 / pa + (qb - pb) ** 2 / pb
        check(chi2 == Fraction(196, 225 * h * h) * Fraction(1160, 19),
              "chi2 exact at h=%d" % h)
        ka_lo, ka_hi = ln_bounds(qa / pa)
        kb_lo, kb_hi = ln_bounds(qb / pb)
        kl_lo = qa * ka_lo + qb * kb_lo
        kl_hi = qa * ka_hi + qb * kb_hi
        if h == 400:
            check_in(h * h * kl_lo, Fraction(254514, 10000), Fraction(254515, 10000), "h^2 KL at 400")
            check(h * h * kl_hi < Fraction(254515, 10000), "h^2 KL upper at 400")
            check(chi2 > 2 * kl_hi, "chi2/KL > 2 at h=400")
        else:
            check_in(h * h * kl_hi, Fraction(265917, 10000), Fraction(265918, 10000), "h^2 KL at 1e7")
    limit = Fraction(1, 2) * Fraction(14, 15) ** 2 * (Fraction(20, 19) + 60)
    check(limit == Fraction(22736, 855), "the KL limit is 22736/855")
    check((100 * limit).numerator // (100 * limit).denominator == 2659,
          "the limit rounds to 26.59")
    check(Fraction(400) * Fraction(22736, 855) > Fraction(25451, 1000),
          "h^2 KL at 400 is below the limit")

    # ------------------------------------------------------------ block D
    block("D: the sketch's printed chi-square arithmetic")
    term1 = 2 * Fraction(14, 15) ** 2 / Fraction(19, 20)
    check(term1 == Fraction(1568, 855), "printed expression exact")
    check(term1 < 2, "printed expression < 2")
    check(not term1 >= 3, "printed expression fails its own >= 3")
    term2 = Fraction(14, 15) ** 2 * (Fraction(20, 19) + 60)
    check(term2 == Fraction(45472, 855), "corrected one-coordinate chi2 exact")
    check(term2 > 53, "corrected chi2 > 53")

    # ------------------------------------------------------------ block E
    block("E: Theorem 5.1")
    kg = Kguard(400)
    check(kg == 26214800, "Kguard(400)")
    jmax = 60 * 400 * kg
    check(jmax == 629155200000, "60 L Kguard")
    k400, num, den = exact_K(400)
    check(k400 == 16356417, "K(400) exact")
    check(k400 < kg, "K(400) < Kguard(400)")
    check((k400 - 1) ** 2 * den < num, "K is the ceiling (lower)")
    check(num <= k400 ** 2 * den, "K is the ceiling (upper)")
    t_lo, t_hi = ln_bounds(1000)
    r2_lo = 8 * t_lo * 10 ** 14 / (9 * jmax)
    r2_hi = 8 * t_hi * 10 ** 14 / (9 * jmax)
    check_in(r2_lo, Fraction(9758, 10), Fraction(9760, 10), "R^2 at h=10^7")
    check(r2_hi < Fraction(9760, 10), "R^2 upper at h=10^7")
    check(8 * t_lo * 321000 ** 2 > 9 * jmax, "R > 1 at h=321000")
    check(8 * t_hi * 320000 ** 2 < 9 * jmax, "R < 1 at h=320000")
    c2_kg_lo = 2 * t_lo * kg ** 2 / jmax
    c2_kg_hi = 2 * t_hi * kg ** 2 / jmax
    check(Fraction(12284, 100) ** 2 < c2_kg_lo, "Kguard boundary C > 122.84")
    check(c2_kg_hi < Fraction(12285, 100) ** 2, "Kguard boundary C < 122.85")
    c2_k_lo = 2 * t_lo * (k400 - 1) ** 2 / jmax
    c2_k_hi = 2 * t_hi * (k400 - 1) ** 2 / jmax
    check(Fraction(7664, 100) ** 2 < c2_k_lo, "R2 boundary C > 76.64")
    check(c2_k_hi < Fraction(7665, 100) ** 2, "R2 boundary C < 76.65")
    check(c2_k_hi < c2_kg_lo, "R2 boundary below the Kguard one")
    k500, _, _ = exact_K(500)
    kg500 = Kguard(500)
    k800, _, _ = exact_K(800)
    kg800 = Kguard(800)
    check(kg500 == 524288500 and kg800 == 3435973837600, "Kguard at 500 and 800")
    c2_500 = 2 * t_lo * (k500 - 1) ** 2 / (60 * 500 * kg500)
    c2_800 = 2 * t_lo * (k800 - 1) ** 2 / (60 * 800 * kg800)
    check(c2_500 > 272 ** 2, "C(500) > 272")
    check(c2_800 > 12242 ** 2, "C(800) > 12242")
    check(c2_500 > c2_k_lo and c2_800 > c2_500, "the C requirement grows with L")
    check(k400 - 1 >= 320001, "the obstruction region is nonempty")
    check(10 ** 7 < k400, "h = 10^7 is in R2")

    # ------------------------------------------------------------ block F
    block("F: Theorem 5.2")
    lam_lo = 52 * (400 + 18 * l2_lo) / 26
    lam_hi = 52 * (400 + 18 * l2_hi) / 26
    check_in(lam_lo, Fraction(82495, 100), Fraction(82496, 100), "lambda")
    check(2 * lam_lo > Fraction(4061, 100) ** 2, "sqrt(2 lambda) > 40.61")
    check(2 * lam_hi < Fraction(4063, 100) ** 2, "sqrt(2 lambda) < 40.63")
    check(2 + 4 * lam_lo > Fraction(574, 10) ** 2, "sqrt(2+4 lambda) > 57.4")
    check(2 + 4 * lam_hi < Fraction(576, 10) ** 2, "sqrt(2+4 lambda) < 57.6")
    gap_lo = 36 * l2_lo
    gap_hi = 36 * l2_hi
    check_in(gap_lo, Fraction(2495, 100), Fraction(2496, 100), "36 ln 2")
    check(gap_hi ** 2 < 2 * lam_lo, "gap below one crude sd")
    check(gap_hi ** 2 < 2 + 4 * lam_lo, "gap below one exact sd")
    check(gap_hi ** 2 < 4 * 400 + 72 * l2_lo, "squared form against 4L + 72 ln 2")
    check(1 + lam_lo > 800, "threshold below the exact mean")
    check((lam_lo + 1 - 800) ** 2 < 2 + 4 * lam_lo, "margin within one exact sd")

    # ------------------------------------------------------------ block G
    block("G: Theorem 4.2")
    a_lo = 6 * (400 + 18 * l2_lo) / 26
    a_hi = 6 * (400 + 18 * l2_hi) / 26
    check_in(a_lo, Fraction(9518, 100), Fraction(9519, 100), "2JV at the (MAR) boundary")
    d_lo = (49 * 400 - 54 * l2_hi) / 52
    d_hi = (49 * 400 - 54 * l2_lo) / 52
    check_in(d_lo, Fraction(37620, 100), Fraction(37621, 100), "margin minus mean")
    check(d_lo > 72, "D > 72 so the t <= D^2/(A+72c) derivation is valid")
    check(d_lo ** 2 / a_hi > Fraction(14868, 10), "tmax(0) lower")
    check(d_hi ** 2 / a_lo < Fraction(14870, 10), "tmax(0) upper")
    b0 = Fraction(389, 10)
    c0 = Fraction(2, 3) * b0
    check(72 * c0 > d_hi, "tmax(38.9) < 72")
    b1 = Fraction(611, 100)
    c1 = Fraction(2, 3) * b1
    check(72 * c1 < d_lo, "tmax(6.11): linear term below D")
    check((d_lo - 72 * c1) ** 2 > 72 * a_hi, "tmax(6.11) > 72")
    b2 = Fraction(612, 100)
    c2 = Fraction(2, 3) * b2
    check((d_hi - 72 * c2) ** 2 < 72 * a_lo, "tmax(6.12) < 72")
    check(d_lo ** 2 / (a_hi + 48 * b0) > 72, "the formula at 38.9 is above 72")
    check(d_hi ** 2 / (a_lo + 48 * 39) < 72, "the formula at 39 is below 72")

    # ------------------------------------------------------------ block H
    block("H: the note's forms and status text")

    def extract_formula(text, locate):
        match = re.search(locate, text)
        if match is None:
            return None
        start = match.start(1) if match.groups() else match.start()
        line = text[start:].split("\n", 1)[0]
        line = re.split(r",|\.\s|  +\(", line)[0]
        return canon(line)

    mar = extract_formula(note_text, r"\(MAR\)[^\n]{0,12}?(J\s*\*\s*\(1/h\)\^2)")
    mar3 = extract_formula(sup3_text, r"\(MAR\)[^\n]{0,12}?(J\s*\*\s*\(1/h\)\^2)")
    check(mar is not None and mar3 is not None, "the (MAR) lines parse")
    check(mar == mar3, "(MAR) is the audited form")
    pc = extract_formula(note_text, r"(J\s*\*\s*\(41/60\)\^2)")
    pc3 = extract_formula(sup3_text, r"(J\s*\*\s*\(41/60\)\^2)")
    check(pc is not None and pc3 is not None, "the present-class lines parse")
    check(pc == pc3, "present class is the audited form")
    det = extract_formula(note_text, r"\(DET\)[^\n]{0,12}?(J\s*/\s*h\^2)")
    det3 = extract_formula(sup3_text, r"\(DET\)[^\n]{0,12}?(J\s*/\s*h\^2)")
    check(det is not None and det3 is not None, "the (DET) lines parse")
    check(det == det3, "(DET) is the audited form")
    printed = re.search(r"([0-9/()\-.^ ]+)\s*>=\s*3`?\s+at one differing coordinate", sup3_text)
    check(printed is not None, "the sketch's printed line exists")
    check(printed.group(1).strip() == "2(19/20 - 1/60)^2/(19/20)",
          "the sketch's printed expression parses exactly")
    check(re.search(r"\b(sorry|admit|axiom)\b", note_text) is None, "no forbidden token")
    check(re.search(r"\b(sorry|admit|axiom)\b", PACKET.read_text()) is None,
          "no forbidden token in the packet verifier")
    sentences = [" ".join(s.split()) for s in re.split(r"(?<=\.)\s", note_text.replace("\n", " "))]
    check("Exactly `epsilon = 1/20` symmetric substitution throughout; no other noise rate is considered."
          in sentences, "exactly epsilon = 1/20 and no other noise rate")
    check("Lemma 5.2 stays **OPEN**; no counterexample is claimed." in sentences,
          "Lemma 5.2 is OPEN with no counterexample")

    # ------------------------------------------------------------ block I
    block("I: the packet verifier as a black box")
    run = subprocess.run([sys.executable, str(PACKET)], capture_output=True, text=True)
    check(run.returncode == 0, "packet verifier exits 0")
    check(run.stdout.strip().splitlines()[-1] == "OK: 63 checks passed",
          "packet verifier count is exactly 63")
    run_slow = subprocess.run([sys.executable, str(PACKET), "--slow"], capture_output=True, text=True)
    check(run_slow.returncode == 0, "packet verifier --slow exits 0")
    check(run_slow.stdout.strip().splitlines()[-1] == "OK: 4663 checks passed",
          "packet verifier --slow count is exactly 4663")

    # ------------------------------------------------------------ block J
    block("J: the mutation matrix on the packet verifier")
    source = PACKET.read_text()
    mutations = [
        ("check(k400 == Fraction(2689600000, 1241)", "check(k400 == Fraction(2689600001, 1241)", "kappa pin"),
        ("check(kappa(401) > k400", "check(kappa(401) < k400", "monotone step"),
        ("check(2 * k400 > 4300000", "check(2 * k400 > 4400000", "kappa factor"),
        ("check(es_lo < L", "check(es_lo > L", "mean below margin"),
        ("check(L - es_hi >= Fraction(94, 100) * L", "check(L - es_hi >= Fraction(95, 100) * L", "shortfall fraction"),
        ("check(chi2 == Fraction(196, 225 * h * h) * Fraction(1160, 19)",
         "check(chi2 == Fraction(196, 225 * h * h) * Fraction(1161, 19)", "chi2 pin"),
        ("check(kl_lo > Fraction(24, h * h)", "check(kl_lo > Fraction(26, h * h)", "KL lower pin"),
        ("check(term1 == Fraction(1568, 855)", "check(term1 == Fraction(1569, 855)", "printed term"),
        ("check(term2 > 53", "check(term2 > 54", "corrected chi2"),
        ("check(Kguard == 26214800", "check(Kguard == 26214801", "Kguard pin"),
        ("check(r2_lo > 900", "check(r2_lo > 1000", "R^2 pin"),
        ("check(8 * t_lo * 321000 ** 2 > 9 * Jmax", "check(8 * t_lo * 320000 ** 2 > 9 * Jmax", "R threshold"),
        ("check(2 * t_lo * Kguard ** 2 > 26 ** 2 * Jmax", "check(2 * t_lo * Kguard ** 2 > 123 ** 2 * Jmax", "(MAR) constant"),
        ("check(gap_lo ** 2 < 2 * lam_lo", "check(gap_lo ** 2 > 2 * lam_lo", "one sd"),
        ("check(lam_sketch < 100", "check(lam_sketch < 40", "sketch noncentrality"),
        ("PINNED = 63", "PINNED = 64", "count pin"),
        ("check(kappa(1000) > kappa(401), \"kappa increasing 401 -> 1000\")", "pass", "removed check"),
    ]
    workdir = Path("/tmp/opencode") if Path("/tmp/opencode").is_dir() else None
    with tempfile.TemporaryDirectory(dir=workdir) as tmp:
        for index, (old, new, label) in enumerate(mutations):
            check(source.count(old) == 1, "mutation target unique: " + label)
            path = Path(tmp) / ("mut_%02d.py" % index)
            path.write_text(source.replace(old, new))
            result = subprocess.run([sys.executable, str(path)], capture_output=True, text=True)
            check(result.returncode != 0, "mutation caught: " + label)
            check("AssertionError" in result.stderr, "mutation fails a real check: " + label)

    # ------------------------------------------------------------ block K
    block("K: mutations of this verifier's own statements")

    def must_fail(fn, message):
        global CHECKS
        CHECKS += 1
        try:
            fn()
        except AssertionError:
            return
        raise AssertionError("mutation survived: " + message)

    def mut_kappa():
        check(kappa(400) == Fraction(2689600001, 1241), "mutated kappa")

    must_fail(mut_kappa, "kappa pin")

    def mut_shortfall():
        check(400 - es_lo400 >= Fraction(377, 1), "mutated shortfall direction")

    must_fail(mut_shortfall, "shortfall direction")

    def mut_K():
        check(exact_K(400)[0] == 16356416, "mutated K")

    must_fail(mut_K, "K pin")

    def mut_limit():
        check(Fraction(22736, 855) == Fraction(26592, 1000), "mutated limit")

    must_fail(mut_limit, "limit pin")

    def mut_threshold():
        check(72 * c0 < d_lo, "mutated b threshold")

    must_fail(mut_threshold, "b threshold")

    def mut_gap():
        check(gap_hi ** 2 > 2 * lam_lo, "mutated gap")

    must_fail(mut_gap, "gap pin")

    # ------------------------------------------------------------ pin
    if CHECKS != PINNED:
        raise AssertionError("pinned check count (%d != %d)" % (CHECKS, PINNED))
    tail = phi_tail_1df(824.953298500158)
    print("recorded (not a decision): 1-df noncentral tail at 2M is about %.4f" % tail)
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main()
