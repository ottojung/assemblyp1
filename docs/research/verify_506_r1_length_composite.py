#!/usr/bin/env python3
"""Finite verifier for docs/research/r1-length-composite-506.md (#506).

Standard library only; exact integer/Fraction arithmetic (no floats).
ln 2 is bracketed by the all-positive atanh series with an explicit
geometric tail; e is bracketed by its factorial series with an explicit
tail.  Finite checks are evidence for the instances and constant
inequalities they name; universal statements rest on the endpoint +
monotonicity arguments in the note.
"""

from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ============================================================ e bracket
# e = sum_{k>=0} 1/k!.  Partial sum through k=5 is a lower bound.
# Tail from k=6: each term <= previous / 7, so tail <= (1/6!)/(1-1/7).
part = sum(Fraction(1, f) for f in (1, 1, 2, 6, 24, 120))
e_lo = part
e_hi = part + Fraction(1, 720) * Fraction(7, 6)
check(e_lo >= Fraction(27, 10), "e >= 27/10")
check(e_hi <= Fraction(28, 10), "e <= 28/10")

# ============================================================ ln 2 bracket
# ln 2 = 2 * sum_{k>=0} (1/3)^{2k+1} / (2k+1), all terms positive.
def ln2_partial(terms):
    s = Fraction(0)
    for k in range(terms):
        s += Fraction(1, 3) ** (2 * k + 1) / (2 * k + 1)
    return 2 * s


ln2_lo = ln2_partial(12)
# Tail from k=12: ratio of successive terms < 1/9.
ln2_tail = 2 * Fraction(1, 3) ** 25 / 25 * Fraction(9, 8)
ln2_hi = ln2_lo + ln2_tail
check(ln2_lo >= Fraction(693, 1000), "ln2 >= 0.693")
check(ln2_hi <= Fraction(7, 10), "ln2 <= 0.7")

# ============================================================ A: c_B reduction
# c_B = (ln2)/(684 v5), v5 = 45472/855; 684/855 = 4/5.
check(Fraction(684, 855) == Fraction(4, 5), "684/855 = 4/5")
check(
    ln2_lo >= Fraction(45472, 65625),
    "ln2 >= 45472/65625, so (ln2)/(684 v5) >= 1/52500",
)

# ============================================================ B: R1 arithmetic
for L in range(400, 2001):
    check(6 * L > 5 * L, f"6L/5 > L at L={L}")
    check(L + 1 < Fraction(6 * L, 5) or (6 * L) % 5 == 0 and L + 1 < 6 * L // 5,
          f"L+1 < 6L/5 at L={L}")
    # integer upper R1 edge: ceil(6L/5)-1 >= L+1
    check(-((-6 * L) // 5) - 1 >= L + 1, f"ceil(6L/5)-1 >= L+1 at L={L}")
check((6 * 400) // 5 == 480, "6*400/5 = 480 integer")
check(480 - 1 == 479, "R1 at L=400 is h=401..479")
check(-((-6 * 401) // 5) == 482, "ceil(6*401/5) = 482")
check(482 - 1 >= 402, "R1 at L=401 is h=402..481")
check(6 * 401 - 5 * 481 > 0, "481 < 6*401/5 = 481.2")
check(35 - 30 == 5, "|R1| = 5 at L=30 (h=31..35)")
check(119 - 100 == 19, "|R1| = 19 at L=100 (h=101..119)")

# ============================================================ C: caps / constants
check(Fraction(10 ** 8, 52500 * 1000) >= 1, "C0*c_B/1000 >= 1")
check(Fraction(10 ** 8, 52500 * 1000) == Fraction(40, 21), "C0*c_B/1000 = 40/21")
check(Fraction(10 ** 8, 52500) >= 1000, "C0*c_B >= 1000 (audited form)")
check(4096 * 52500 == 215040000, "c_q = 4096/c_B = 215040000")
for u in range(3, 1001):
    check(u + 1 <= Fraction(4 * u, 3), f"(u+1) <= 4u/3 at u={u}")
    check(3072 * (u + 1) <= 4096 * u, f"3072(u+1) <= 4096u at u={u}")
    check(1536 * (u + 1) >= 1000 * u, f"1536(u+1) >= 1000u at u={u}")
check(3072 * 4 == 4096 * 3, "3072(u+1) = 4096u at u=3 (equality)")
check(1536 * 400 ** 3 * 4 >= 1, "N_q argument >= 1 at B=L=400, u=3")

# ============================================================ D: Kguard
check(Fraction(1027, 1000) ** 2 >= Fraction(3307, 3136), "sqrt(V) <= 1027/1000")
check(1027 ** 25 <= 2 * 1000 ** 25, "(1027/1000)^25 <= 2")

# ============================================================ E: gap thresholds
check(Fraction(4650, 49) <= 400, "4650/49 <= 400 (P(P+1)/2 >= L)")
check(Fraction(7, 25) * 400 + 1 < Fraction(2, 5) * 400 - 1, "7L/25+1 < 2L/5-1 at L=400")
check(Fraction(25, 3) < 400, "25/3 < 400 (nearest-window uniqueness)")
check(Fraction(50, 3) < 400, "50/3 < 400 (increment step)")
check(Fraction(13, 50) * 400 - 1 > Fraction(7, 50) * 400, "13L/50-1 > 7L/50 at L=400")
check(Fraction(2, 7) - Fraction(1, 50) - Fraction(1, 1000) == Fraction(1853, 7000),
      "gap coefficient = 1853/7000")
check(Fraction(1853, 7000) >= Fraction(1, 4), "1853/7000 >= 1/4")
check(144 <= 400, "|S| >= 144 at L >= 400")
P = Fraction(7, 50) * 400
check(P <= 400, "P <= L at L=400")
check(P * (P + 1) / 2 >= 400, "P(P+1)/2 >= L at P=7L/50, L=400")

# ============================================================ F: per-window mgf
# type-11: (19/20)e^{-1}+e/60+1/30 <= 2^{-6/5}
# e >= 27/10 gives e^{-1} <= 10/27; e <= 28/10 gives e <= 14/5.
type11 = Fraction(19, 20) * Fraction(10, 27) + Fraction(14, 5) / 60 + Fraction(1, 30)
check(2 ** 6 * (type11.numerator ** 5) <= type11.denominator ** 5,
      "type-11 factor <= 2^{-6/5}")
# type-10: (19/20)e+e^{-1}/60+1/30 <= 27/10 <= 2^{29/20}
type10 = Fraction(19, 20) * Fraction(14, 5) + Fraction(10, 27) / 60 + Fraction(1, 30)
check(type10 <= Fraction(27, 10), "type-10 factor <= 27/10")
check(27 ** 20 <= 10 ** 20 * 2 ** 29, "27/10 <= 2^{29/20}")
# type-01: 19/20+(e+e^{-1})/60+1/60 <= 51/50 <= 2^{1/25}
type01 = Fraction(19, 20) + (Fraction(14, 5) + Fraction(10, 27)) / 60 + Fraction(1, 60)
check(type01 <= Fraction(51, 50), "type-01 factor <= 51/50")
check(51 ** 25 <= 50 ** 25 * 2, "51/50 <= 2^{1/25}")
# plain Hoeffding is insufficient: exponent 81/1250 vs ln2/3
check(Fraction(81, 1250) < Fraction(693, 3000), "81/1250 < ln2/3 (Hoeffding short by 4)")
check(Fraction(11, 75) * 400 >= Fraction(6, 5), "mgf repair at L=400: (11/75)L >= 6/5")

# ============================================================ G: decay endpoints
# eps_L: 4L^2 2^{-(69/1000)L+11/5} <= 1/50 at L=400.
# 400 gives exponent 127/5; it suffices that 200*L^2 <= 2^25 and 25 <= 127/5.
check(200 * 400 ** 2 <= 2 ** 25, "200 L^2 <= 2^25 at L=400")
check(Fraction(25) <= Fraction(127, 5), "25 <= 127/5")
# monotone ratio for eps: ((L+1)/L)^2 2^{-31/500} <= 1 at L=400
check(401 ** 1000 <= 2 ** 31 * 400 ** 1000, "eps monotone ratio at L=400")
# TV coefficient: (800/7)L^2 2^{-19L/75+2} <= 1/1000 at L=400.
# It suffices that (800/7)L^2*4*1000 <= 2^37 and 37 <= 19*400/75.
check(Fraction(800, 7) * 400 ** 2 * 4 * 1000 <= 2 ** 37, "TV term <= 2^37 at L=400")
check(37 <= Fraction(19 * 400, 75), "37 <= 19*400/75")
# monotone ratio for TV: ((L+1)/L)^2 2^{-19/75} <= 1 at L=400
check(401 ** 150 <= 2 ** 19 * 400 ** 150, "TV monotone ratio at L=400")

# ============================================================ H: budgets
check(Fraction(27, 10) ** 8 >= 512, "e^8 >= 512")
check(Fraction(27, 10) ** 25 >= 22 ** 8, "e^{25/8} >= 22")
check(Fraction(25, 3) >= 8, "Bernstein exponent 25/3 >= 8")
check(Fraction(98, 100) ** 2 * Fraction(25, 3) >= 8, "(0.98)^2*25/3 >= 8")
check(Fraction(1, 22) + Fraction(1, 256) <= Fraction(1, 20), "1/22+1/256 <= 1/20")
check(Fraction(1, 48) + Fraction(3, 256) <= Fraction(1, 24), "1/48+3/256 <= 1/24")
check(100 >= 76, "D(1/2||1/20) >= ln2 iff 100 >= 76")
check(144 >= 92, "D(1/2||1/24) >= ln2 iff 144 >= 92")

# ============================================================ I: floors and work
check(37 ** 4 <= 192 * 10 ** 4, "192^{1/4} >= 37/10")
check(3 ** 3 * 160000 <= 250 ** 3, "(3/250)^{3/4} <= 1/20")
check(400 <= 1000 * 3 * 400, "L <= 1000 u n at L=n=400, u=3")
for u in range(3, 101):
    for NA in (1, 2, 10, 100, 1000, 10 ** 6):
        check(2 * (u + 1) * (NA + 1) <= 12 * u * NA,
              f"n <= 12u N_A envelope at u={u}, N_A={NA}")
for L in range(2, 51):
    for d in range(0, 2 * L + 2):
        check((5 * d >= 2 * L - 5) == (d >= Fraction(2 * L, 5) - 1),
              f"WinSep integer form at L={L}, d={d}")

# ============================================================ J: pairwise context
for u in range(3, 101):
    check(3 * (u - 2) >= u, f"3(u-2) >= u at u={u}")
    check(192 * (u + 2) <= 256 * (u + 1), f"192(u+2) <= 256(u+1) at u={u}")
for u in range(3, 51):
    d = Fraction(2) ** (1 - u)
    check(1 - (1 - d) ** 2 == Fraction(2) ** (2 - u) * (1 - Fraction(2) ** (-u)),
          f"dyadic identity at u={u}")

# ============================================================ K: R1 nonemptiness constants
# Azuma chain: 49L^2/(800h) > 49L/960 for h < 6L/5, and 2 ln L < 49L/960.
check(Fraction(49, 800) / Fraction(6, 5) == Fraction(49, 960), "band-edge exponent")
check(Fraction(49, 800) / Fraction(6, 5) >= Fraction(49, 960), "strict for h < 6L/5")
# ln 400 < 9 ln 2 (400 < 512), hence 2 ln 400 < 18 ln2 < 13 < 49*400/960.
check(400 < 512, "400 < 512")
check(2 * 9 * ln2_hi < Fraction(49 * 400, 960), "2 ln 400 < 49*400/960")

print(f"r1-length-composite checks passed ({CHECKS} checks)")
