#!/usr/bin/env python3
"""Independent audit verifier for x10-o4-grow-506.md (#506 milestone 2, O4).

Written from the definitions for the audit `x10-o4-grow-506-review.md`;
it shares no code with the author's `verify_506_x10_o4_grow.py` (it does
not import it and was not derived from it).

Standard library only; every decision is exact integer/Fraction
arithmetic; no randomness.  Rational bounds for exp/log are Taylor
partial sums with Lagrange/alternating remainders proved inline:

  e^x   >= sum_{k<=n} x^k/k!                     (x >= 0)
  e^-x  <= 1 / (sum_{k<=n} x^k/k!)               (x >= 0)
  e^-x  >= sum_{k<=2m+1} (-x)^k/k!               (x >= 0, alternating)

Blocks:
  [A] channel, slice means, threshold and gap identities;
  [B] Lemma V (untilted and tilted variance) as exact linear forms;
  [C] Lemma M (mgf coefficient) and Lemma TILT (shift, rate, maximiser);
  [D] Lemma LT Fourier constants (Gaussian integral, Riemann tail, net);
  [E] gate arithmetic (q_d in both regimes, c0*L*u, final K);
  [F] literal H_d facts at L = 20000, the D = 2000 obstruction, scaled
      present-set decision logic (evidence only);
  [G] repaired-note and gap-map text.
"""

import sys
from fractions import Fraction as Q

HERE = None
try:
    from pathlib import Path
    HERE = Path(__file__).resolve().parent
except Exception:  # pragma: no cover - pathlib is standard
    pass

CHECKS = 0
FAILED = []


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILED.append(label)


# ---------------------------------------------------------------- exp bounds
def exp_lower(x, n=14):
    """sum_{k<=n} x^k/k!  <=  e^x, x >= 0 (Lagrange remainder is positive)."""
    total = Q(1)
    term = Q(1)
    for k in range(1, n + 1):
        term = term * x / k
        total += term
    return total


def expneg_upper(x, n=14):
    """e^{-x} <= 1 / sum_{k<=n} x^k/k!, x >= 0."""
    return 1 / exp_lower(x, n)


def expneg_lower_alt(x, n=15):
    """e^{-x} >= sum_{k<=n} (-x)^k/k! for odd n, x >= 0 (alternating series)."""
    total = Q(1)
    term = Q(1)
    for k in range(1, n + 1):
        term = term * (-x) / k
        total += term
    return total


# ================================================================== [A]
print("[A] channel, slice means, threshold, gap")
alpha = Q(1, 60)
beta = Q(14, 15)
for s_eq in (True, False):
    k = Q(19, 20) if s_eq else Q(1, 60)
    ok(k == alpha + beta * (1 if s_eq else 0), "K(s,a) = alpha + beta*[s=a]")

# mu0 = alpha^2 + 2 alpha beta / L  and  thr + a_gap = mu0 + beta^2/L
for L in (20000, 40000, 10 ** 6):
    mu0 = alpha ** 2 + 2 * alpha * beta / L
    thr = mu0 + Q(98, 225) / L
    ok(thr + Q(98, 225) / L == mu0 + beta ** 2 / L,
       f"true-lag mean = thr + beta^2/L at L={L}")
    ok(beta ** 2 / L - Q(98, 225) / L == Q(98, 225) / L,
       f"a_gap = beta^2/L - tau_P at L={L}")

# ================================================================== [B]
print("[B] Lemma V: exact linear forms in y (y = L - d >= 15000)")
a2 = alpha ** 2
a4 = a2 ** 2


def var_num_untilted(y):
    """Lower bound for y^2*Var(Z): good p(1-p) minus 2*(covariance sum)."""
    good = (y - 2) * a2 * (1 - a2)
    cov = y * a4 + 2 * Q(361, 24000) + 2 * (a2 * Q(361, 400))
    return good - 2 * cov


def var_num_tilted(y):
    """Lower bound for e^{s} y^2 Var_theta(Z), s = theta/y."""
    good = (y - 2) * a2 * (1 - a2)
    cov = y * a4 + 4 * Q(17, 1000)
    return good - 2 * cov


for y in (15000, 15001, 20000, 123457, 10 ** 7):
    ok(var_num_untilted(y) >= Q(y, 3700), f"Var(Z) >= 1/(3700 y) at y={y}")
    ok(var_num_tilted(y) >= Q(y, 4000), f"Var_theta(Z) >= e^-s/(4000 y) at y={y}")
ok(var_num_untilted(15001) - var_num_untilted(15000) >
   Q(1, 3700), "untilted numerator grows faster than y/3700")
ok(var_num_tilted(15001) - var_num_tilted(15000) >
   Q(1, 4000), "tilted numerator grows faster than y/4000")

# ================================================================== [C]
print("[C] Lemma M and Lemma TILT")
kmgf = Q(1, 2700) + Q(338, 675 * 20000) + Q(724, 1000 * 20000)
ok(kmgf <= Q(1, 2000), "mgf coefficient <= 1/2000")
ok(4 * (Q(19, 2400) + Q(1, 16)) * Q(16, 9) == Q(338, 675),
   "exact identity 4(19/2400+1/16)(16/9) = 338/675")
ok(Q(15000) * (1 - Q(197, 225)) >= 4000 * Q(98, 225),
   "tilt shift at theta=2000 covers a_gap (using e^-2/15 <= 197/225)")
ok(expneg_upper(Q(2, 15)) <= Q(197, 225), "e^-2/15 <= 197/225 (tight bound)")
ok(Q(98, 225) ** 2 * 500 <= 95, "sup rate <= 95/L")
ok(Q(98, 225) * 1000 <= 2000, "maximiser 435.56 <= 2000")
ok(Q(4364, 10) != Q(98, 225) * 1000,
   "the note's printed maximiser 436.4 is a slip (true 435.56)")

# ================================================================== [D]
print("[D] Lemma LT: Gaussian integral, Riemann tail, net atom")
# int_{-2}^{2} e^{-s^2/2} ds = 2 sum_k (-1)^k 2^{2k+1}/((2k+1) 2^k k!)
def gauss_partial(m):
    total = Q(0)
    for k in range(m + 1):
        total += 2 * Q((-1) ** k * 2 ** (2 * k + 1), (2 * k + 1) * 2 ** k) / \
            _fact(k)
    return total


def _fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


s4 = gauss_partial(4)
s5 = gauss_partial(5)
s7 = gauss_partial(7)
ok(s4 == Q(2332, 945), "Taylor to s^8 gives exactly 2332/945")
ok(s5 <= s7 <= s4, "alternating remainders: S5 <= S7 <= S4")
ok(s7 * Q(7, 44) >= Q(38, 100), "corrected Gaussian lower bound >= 0.38")
ok(s4 * Q(7, 44) >= Q(392, 1000) and s7 * Q(7, 44) < Q(392, 1000),
   "2332/945 is an UPPER bound: 0.3926 is not justified")

# tail: int_{1.371}^inf e^{-s^2/2} ds, 400 left rectangles + tail beyond 4
NINT = 400
lo, hi = Q(1371, 1000), Q(4)
width = (hi - lo) / NINT
riemann = Q(0)
for k in range(NINT):
    s = lo + k * width
    riemann += width * expneg_upper(s * s / 2)
riemann += expneg_upper(Q(8)) / 4
ok(riemann <= Q(23, 100), "Riemann tail integral <= 0.23")

# conservative net: (S7/(2pi) - Taylor) * removed * good * sqrt(2400) - tail
taylor = Q(17, 100)
central = (s7 * Q(7, 44) - taylor) * Q(648, 1000) * Q(93, 100) * 49
tail = 76 * Q(23, 100) * Q(25, 157)
ok(Q(49) ** 2 >= 2400, "sqrt(2400) >= 49")
ok(expneg_lower_alt(Q(64, 1000)) >= Q(93, 100), "e^-0.064 >= 0.93")
ok(1 - Q(192, 1000) - Q(16, 100) == Q(648, 1000), "removed factor 0.648")
ok((central - tail) * Q(13, 15) >= Q(1, 2000),
   "net atom still >= 1/2000 with corrected constants")

# ================================================================== [E]
print("[E] gate arithmetic")
c0 = Q(1, 250)


def gate_ok(u, L):
    """2000*sqrt(L*c0*L*u)*e^{-0.313u} <= 1/50, squared, exactly."""
    # e^{-0.313u} <= (1000/1367)^u since e^{0.313} >= 1.367
    return (2000 ** 2) * L * L * (c0 * u) * Q(1000, 1367) ** (2 * u) <= Q(1, 2500)


ok(exp_lower(Q(313, 1000), 4) >= Q(1367, 1000), "e^0.313 >= 1.367")
ok(gate_ok(3600, 10 ** 400), "q_d bound, L = 10^400 at u = 3600")
ok(gate_ok(9360, 10 ** 400), "q_d bound, L = 10^400 at the loose u = 9360")
ok(Q(9360, 250) <= 49, "c0*u <= 49 for u <= 9360")
# case L > 10^400: 2000*(3.8+0.01*960)*10^{-400*0.878} <= 1/50
ok(Q(134, 10) * 10 ** 0 <= Q(2, 100) * 10 ** 351, "case L>10^400 numerics")
ok(26800 * Q(1, 10 ** 351) <= Q(2, 100), "26800*10^-351 <= 1/50")
ok(c0 * 3600 * 20000 >= 288000, "c0*L*u >= 288000")
ok(Q(49, 12500) == c0 * Q(49, 50), "E[r_d] coefficient = 49/12500")
ok(Q(20000 * 7 * 50, 6 * 4 * 49) <= 6000000, "final K <= 6*10^6")

# ================================================================== [F]
print("[F] literal finite facts (evidence only for the displayed instances)")


def word_H(L, d):
    w = ["A"] * L
    w[0] = "T"
    w[d] = "C"
    w[d + 1] = "G"
    return w


def forward(word, a, c, B):
    L = len(word)
    pa = [p for p in range(L) if word[p] == a]
    pc = [p for p in range(L) if word[p] == c]
    return {((q - p) % L) for p in pa for q in pc if 1 <= (q - p) % L <= B}


for d in (1, 2, 1999, 2000, 5000):
    w = word_H(20000, d)
    mult = {ch: w.count(ch) for ch in "ACGT"}
    D = 5000
    ok(mult == {"A": 19997, "C": 1, "G": 1, "T": 1},
       f"H_{d}: multiplicities A*")
    ok(forward(w, "T", "C", D) == {d} and forward(w, "C", "G", D) == {1},
       f"H_{d}: (T,C)={{{d}}}, (C,G)={{1}} over [1,{D}]")

w = word_H(4002, 2001)
ok(forward(w, "T", "C", 2000) == set() and forward(w, "T", "G", 2000) == set(),
   "D=2000 obstruction H_2001 at L=4002: (T,C), (T,G) empty")


def cand_a_r(word, B):
    L = len(word)
    tc, cg = forward(word, "T", "C", B), forward(word, "C", "G", B)
    tg, gc = forward(word, "T", "G", B), forward(word, "G", "C", B)
    out = []
    if len(tc) == 1 and len(cg) == 1:
        a1, a2 = next(iter(tc)), next(iter(cg))
        if a1 + a2 < L:
            out.append(("A", a1, a2))
    if len(tg) == 1 and len(gc) == 1:
        r1, r2 = next(iter(tg)), next(iter(gc))
        if r1 + r2 < L:
            out.append(("R", r1, r2))
    return out


def spacing_word(L, p1, p2):
    w = ["A"] * L
    w[0] = "T"
    w[p1 % L] = "C"
    w[p2 % L] = "G"
    return w


# completeness on the A* class at L=90, B=24
bad = 0
for a1 in range(1, 25):
    for a2 in range(1, 25):
        if a1 + a2 >= 90:
            continue
        w = spacing_word(90, a1, a1 + a2)
        if cand_a_r(w, 24) != [("A", a1, a2)]:
            bad += 1
ok(bad == 0, "scaled completeness (L=90, B=24): unique correct A candidate")

# exhaustive soundness at L=18, B=6 over every marker placement
bad = 0
defined = 0
for pc in range(1, 18):
    for pg in range(1, 18):
        if pc == pg:
            continue
        w = spacing_word(18, pc, pg)
        cs = cand_a_r(w, 6)
        if cs:
            defined += 1
            typ, x1, x2 = cs[0]
            if len(cs) != 1:
                bad += 1
            elif typ == "A":
                bad += 0 if (pc == x1 and (pg - pc) % 18 == x2) else 1
            else:
                bad += 0 if (pg == x1 and (pc - pg) % 18 == x2) else 1
ok(bad == 0 and defined > 0,
   f"scaled exhaustive soundness (L=18, B=6): {defined} defined, 0 wrong")

# ================================================================== [G]
print("[G] repaired note and gap-map text")
if HERE is not None:
    note = (HERE / "x10-o4-grow-506.md").read_text()
    ok("1/(2000 sqrt" in note, "note states the 1/2000 form")
    ok("R >= 467" in note, "Lemma LT narrowed to R >= 467")
    ok("repair R-A" in note, "dated repair markers present")
    gap = (HERE / "m2-gap-map-506.md").read_text()
    ok("x10-o4-grow-506-review.md" in gap, "gap map cites the review")
    pos = gap.find("x10-o4-grow-506-review.md")
    ok("AUDIT-STATUS" in gap[pos:pos + 2000], "gap map has an AUDIT-STATUS quote")

print(f"\n{CHECKS - len(FAILED)}/{CHECKS} checks passed")
if FAILED:
    print("FAILURES:")
    for f in FAILED:
        print(" -", f)
    sys.exit(1)
print("OK")
