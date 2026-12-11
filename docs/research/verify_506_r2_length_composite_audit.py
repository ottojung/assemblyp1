#!/usr/bin/env python3
"""Finite verifier for docs/research/r2-length-composite-audit-506.md (#506).

Independent re-implementation: imports nothing from the audited verifier.
Standard library only; exact integer/Fraction arithmetic (no floats).
ln 2 is bracketed by the all-positive atanh series with an explicit
geometric tail; e is bracketed by its factorial series with an explicit
tail.  Finite checks are evidence for the instances and constant
inequalities they name; universal statements rest on the endpoint +
monotonicity arguments in the audit note.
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
check(Fraction(9, 8) ** 8 <= e_lo, "e >= (9/8)^8, so e^(1/8) >= 9/8")
check(e_lo ** 3 * Fraction(9, 8) >= 22, "e^(25/8) >= 22")
check(e_lo ** 8 >= 512, "e^8 >= 512 (factor-2 Bernstein still <= 1/256)")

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
check(Fraction(693, 1000) >= Fraction(45472, 65625), "0.693 >= 45472/65625")

# ============================================================ Bcap / C0 / c_B
# Lemma 4.1 needs C0*c_B/1000 >= 1 with c_B = 1/52500, C0 = 10^8.
check(Fraction(10 ** 8, 52500 * 1000) >= 1, "C0*c_B/1000 >= 1")
check(Fraction(10 ** 8, 52500 * 1000) == Fraction(40, 21), "C0*c_B/1000 = 40/21")
check(Fraction(10 ** 8, 52500) >= 1000, "C0*c_B >= 1000 (audited form)")
# c_B itself: (ln2)/(684*v5) >= 1/52500, v5 = 45472/855, 684/855 = 4/5.
check(Fraction(684, 855) == Fraction(4, 5), "684/855 = 4/5")
check(
    Fraction(4, 5) * 45472 / 52500 == Fraction(45472, 65625),
    "684*v5/52500 = 45472/65625",
)
# Completeness scale beats the Bcap denominator: 1536*(u+1) >= 1000*u (u>=3;
# gap = 536u + 1536, increasing).  Spot endpoint + monotonicity in text.
check(1536 * 4 >= 1000 * 3, "1536(u+1)>=1000u at u=3")
# c_q chain: 2*1536*(u+1) <= 4096*u iff u>=3 (gap 1024u-3072).
check(2 * 1536 * 4 == 4096 * 3, "2*1536*(u+1)=4096u at u=3 (equality)")
check(4096 * 52500 == 215040000, "c_q = 4096/c_B = 215040000")
# Ceiling factor: ceil(x) <= 2x for x >= 1; x at completeness scale is huge.
check(1536 * 400 ** 3 * 4 >= 1, "1536 B^4 (u+1)/L >= 1 at B=L=400,u=3")

# ============================================================ Kguard
check(Fraction(1027, 1000) ** 2 >= Fraction(3307, 3136), "sqrt(V) <= 1027/1000")
check(1027 ** 25 <= 2 * 1000 ** 25, "(1027/1000)^25 <= 2")
# J <= Kguard implies J <= 4L 2^{L/25+1} (used for eps/TV/variance bounds):
# Kguard = L*2^{ceil(L/25)} + L <= 2 * L * 2^{L/25+1} since 2^{ceil}<=2^{L/25+1}
# and L <= L*2^{ceil(L/25)} (ceil>=1 for L>=400).
check(2 <= 4, "Kguard envelope coefficient 2 <= 4")

# ============================================================ mgf bounds (Lemma 5.2)
# Per-position E[exp(-xi)] upper bounds with e in [27/10, 28/10]:
#  type11 (a=b!=c): (19/20)e^-1 + e/60 + 1/30 <= 2^{-6/5}
#  type10 (a=c!=b): (19/20)e + e^-1/60 + 1/30 <= 2^{29/20}
#  type01 (a neither): 19/20 + (e+e^-1)/60 + 1/60 <= 2^{1/25}
ehi = Fraction(28, 10)
inv_e_hi = Fraction(10, 27)  # 1/e <= 10/27
u11 = Fraction(19, 20) * inv_e_hi + ehi / 60 + Fraction(1, 30)
check(u11 ** 5 * 64 <= 1, "mgf11 <= 2^{-6/5}")
u10 = Fraction(19, 20) * ehi + inv_e_hi / 60 + Fraction(1, 30)
check(u10 <= Fraction(27, 10), "mgf10 <= 27/10")
check(Fraction(27, 10) ** 20 <= 2 ** 29, "27/10 <= 2^{29/20}")
u01 = Fraction(19, 20) + (ehi + inv_e_hi) / 60 + Fraction(1, 60)
check(u01 <= Fraction(51, 50), "mgf01 <= 51/50")
check(Fraction(51, 50) ** 25 <= 2, "51/50 <= 2^{1/25}")
# Replacement coefficients: type10 (6/5+29/20=53/20) beats type01 (6/5+1/25).
check(Fraction(53, 20) > Fraction(6, 5) + Fraction(1, 25), "type-10 worst case")
# Rate at delta = 7L/50: -(12/25) + (53/20)(7/50) = -109/1000.
check(
    -Fraction(12, 25) + Fraction(53, 20) * Fraction(7, 50) == Fraction(-109, 1000),
    "good-window rate -109/1000",
)
# Lemma 5.2(a) as written uses Hoeffding with exponent 2L(9/25)^2 = (162/625)L.
# The correct Hoeffding exponent for variables in [-1,1] (range length 2) is
# mu^2/(2L) = (81/1250)L, which is NOT >= (ln2)/3.  The conclusion
# P <= 2^{-L/3} is instead supplied by the mgf above at delta=0:
# (6/5)(2L/5 - 1) >= L/3 iff (11/75)L >= 6/5 (true for L>=400, endpoint check).
check(Fraction(81, 1250) < Fraction(693, 3000), "plain Hoeffding exponent < (ln2)/3 (repair needed)")
check(Fraction(11, 75) * 400 >= Fraction(6, 5), "mgf repair exponent covers L/3 at L=400")
check(Fraction(162, 625) >= Fraction(7, 10) / 3, "audited (incorrect) exponent arithmetic")

# ============================================================ decay bounds
# Ratio ((L+1)/L)^2 * 2^{-31/500} <= 1 for L>=400 covers every exponent
# c >= 31/500 (ratio decreasing in L, decreasing in c).
check(Fraction(401, 400) ** 1000 <= 2 ** 31, "monotone ratio at L=400")
for c in (Fraction(69, 1000), Fraction(22, 75), Fraction(19, 75)):
    check(c >= Fraction(31, 500), f"decay exponent {c} >= 31/500")
# eps_L(400) = 4*400^2 * 2^{-127/5} <= 1/50.
check((4 * 400 ** 2 * 50) ** 5 <= 2 ** 127, "eps_L(400) <= 1/50")
# Variance range: 4L^2 2^{-(22/75)L+1} <= 1/100 at L=400 (exponent -349/3).
check((4 * 400 ** 2 * 100) ** 3 <= 2 ** 349, "range bound <= 1/100 at L=400")
# TV coefficient: (800/7)L^2 2^{-(19/75)L+2} <= 1/1000 at L=400 (exponent -298/3).
tv = Fraction(800, 7) * 400 ** 2 * 1000
check(tv ** 3 <= 2 ** 298, "TV coefficient <= 1/1000 at L=400")
# Per-position mean gap at L=400: (14/15)(2/5 - 1/400) >= 9/25 (increasing in L).
check(
    Fraction(14, 15) * (Fraction(2, 5) - Fraction(1, 400)) >= Fraction(9, 25),
    "mean gap >= 9/25 at L=400",
)

# ============================================================ delta algebra / gamma
check(Fraction(4650, 49) <= 400, "triangle threshold 4650/49 <= 400")
check(Fraction(50, 3) < 400, "increment threshold 50/3 < 400")
check(Fraction(25, 3) < 400, "uniqueness threshold 25/3 < 400")
check(Fraction(1, 10) == Fraction(5, 7) * Fraction(7, 50), "bad ratio 2/7 algebra")
check(
    Fraction(2, 7) - Fraction(1, 50) - Fraction(1, 1000) == Fraction(1853, 7000),
    "gamma = 1853/7000",
)
check(Fraction(1853, 7000) >= Fraction(1, 4), "gamma >= 1/4")
# tau condition: h >= 144 suffices; here h >= L >= 400.
check(144 <= 400, "144 <= L <= h")
# Bernstein denominator: 2(L+1) + (2/3)L*tau <= 3L for tau<=1/40, L>=400.
# Divided by L: 2 + 2/L + 1/60 <= 3 iff 2/L <= 59/60 (decreasing in L).
check(Fraction(2, 400) <= Fraction(59, 60), "Bernstein denominator <= 3L at L=400")

# ============================================================ exponents / budgets
check(Fraction(100, 32) == Fraction(25, 8), "Hoeffding exponent 25/8")
check(Fraction(1, 22) + Fraction(1, 256) <= Fraction(1, 20), "soundness 1/22+1/256<=1/20")
check(Fraction(1, 48) + Fraction(3, 256) <= Fraction(1, 24), "completeness 1/48+3/256<=1/24")
check(Fraction(25, 3) >= 8, "Bernstein exponent 25/3 >= 8")
# Factor-2 (two-sided) Bernstein still within the 1/256 allowance:
# 2*exp(-25/3) <= 1/256 iff e^{25/3} >= 512 (checked via e^8 above).
check(Fraction(100, 19) >= 4, "D(1/2||1/20) >= ln2 iff 100>=76")
check(Fraction(144, 23) >= 4, "D(1/2||1/24) >= ln2 iff 144>=92")

# ============================================================ floors: m' guard
check(Fraction(37, 10) ** 4 <= 192, "192^{1/4} >= 37/10")
check(2 * Fraction(37, 10) >= 7, "2*192^{1/4} >= 7")
check(Fraction(3, 250) ** 3 <= Fraction(1, 20) ** 4, "(3/250)^{3/4} <= 1/20")
# X' >= 1 at completeness scale: N_A >= 192 L^3 (B>=L) gives N_A^3/L >= 1.
check((192 * 400 ** 3) ** 3 >= 400, "X'^4 >= 1 at L=400 (increasing in L)")
# Completeness floors: X = 192B^4/L >= 192*400^3; n_b >= 8X-1, N_A >= 4X-3/2 >= X.
X400 = 192 * 400 ** 3
check(4 * X400 - Fraction(3, 2) >= X400, "floor chain N_A >= X at endpoint scale")
# n <= 12*u*N_A coefficient algebra (universal proof in audit Sec. 3):
# nb=u+1, n_b<=2N_A+1, n<=nb*(n_b+1); check the coefficient bound on a grid
# (finite evidence; the expansion is the proof).
for uu in range(3, 60):
    for Na in (1, 2, 5, 50):
        check((uu + 1) * (2 * Na + 2) <= 12 * uu * Na, "n<=12uN_A grid")

# ============================================================ work bound (corrected)
# Bcap^4 <= nL/(1000u) <= n^2 iff L <= 1000*u*n; true since L<=n, u>=3.
check(400 <= 1000 * 3 * 400, "L <= 1000un at smallest case (n>=L>=400,u>=3)")
# WinSep integer form: dist >= 2L/5 - 1 iff 5*dist >= 2L - 5.
for LL in (400, 401, 1000):
    for d in range(0, LL + 1, 37):
        check((5 * d >= 2 * LL - 5) == (Fraction(d) >= Fraction(2 * LL, 5) - 1), "WinSep integer form")

print(f"r2-length-composite-audit checks passed ({CHECKS} checks)")
