#!/usr/bin/env python3
"""Exact checks for the 2026-12-13 repair of Theorem PSK (#506 milestone 2).

Standard library only; integers and fractions.Fraction only; no floats
in any decision; no randomness. Every check is an exact rational
identity or inequality used in docs/research/x10-r1-pass-506.md ss4.3
(Theorem PSK*) and in the dated repair section of
docs/research/x10-r1-pass-audit-506.md.

Checks:
 [A] channel constants entering the gap/variance displays, and the
     upper-gap numerator 49*12 + 2744 = 3332 < 3375 (pairsum_J <= 12);
 [B] Phi(-1/2) >= 2957/9600 via the elementary Taylor integral bound
     (sqrt(2 pi) >= 5/2, i.e. pi >= 25/8);
 [C] pair failure probability exceeds 1/8 (good-reads probability times
     the Berry-Esseen lower tail, C_BE <= 3/5, mu_tot >= 10^4);
 [D] good-reads events: single-pair gap event (n >= 22224 L b^2) and the
     two class-count scale events under that read-count hypothesis;
 [E] variance comparability ratio sigma_+/sigma_- <= 3/2 at L >= 10^8;
 [F] Theta_D <= 1/2 at K = 13 (gap <= 2/b_max = (10/3) g, good event
     hat_gap <= gap + g), and the resulting sigma_+^2 bound;
 [G] work algebra: (1-p)/p bound, n lower-bound denominator, K0;
 [H] consequence threshold: L >= 2^64 * C*C_W/b with ln(C*C_W/b) <= 60
     is excluded; the old 2^58 threshold is insufficient at the new
     constants; p <= 1/2 from L >= 432000 C_W;
 [I] the audit's exact counterexample to the old Gaussian step
     (Bin(1,1/100) at 5 sigma), retained as the reason for the repair;
 [J] balanced-partition size ratio b_max/b_min <= 2 (finite instances;
     the all-b algebra is in the note).
"""

from fractions import Fraction

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAILED: {label}")


# [A] channel constants: y0 = 1/60, d0 = 14/15
check(60 ** 3 == 216000, "60^3 = 216000")
y0d02 = Fraction(1, 60) * Fraction(14, 15) ** 2
d03 = Fraction(14, 15) ** 3
check(y0d02 == Fraction(49, 3375), "y0 d0^2 = 49/3375")
check(d03 == Fraction(2744, 3375), "d0^3 = 2744/3375")
check(6 * 49 + 2744 == 3038 < 3375, "6*y0d0^2 + d0^3 = 3038/3375 <= 1")
check(12 * 49 + 2744 == 3332 < 3375,
      "upper gap numerator 12*49+2744 = 3332 < 3375 (gap <= 1/b_min)")

# [B] Phi(-1/2) >= 2957/9600.
# e^{-u} <= 1 - u + u^2/2 (u >= 0) gives, for a = 1/2,
# int_{-a}^a phi <= (1/sqrt(2pi)) * 2 (a - a^3/6 + a^5/40),
# and sqrt(2pi) >= 5/2 (pi >= 25/8) gives the factor 2/5.
a = Fraction(1, 2)
integ = 2 * (a - a ** 3 / 6 + a ** 5 / 40)
check(integ == Fraction(1843, 1920), "Taylor integral at a=1/2")
check(integ * Fraction(2, 5) == Fraction(1843, 4800), "scaled integral")
phi_bound = (1 - Fraction(1843, 4800)) / 2
check(phi_bound == Fraction(2957, 9600), "Phi(-1/2) >= 2957/9600")
check(Fraction(25, 8) < Fraction(9, 2), "25/8 < 9/2 (pi bracket, sqrt(2pi) in (5/2,3))")

# [C] pair tail after Berry-Esseen error 9/(5 sqrt(mu)), mu >= 10^4,
# and P(fail) > 1/8 against P(good) >= 187/250.
check(100 ** 2 == 10 ** 4, "sqrt(10^4) = 100")
be_err = Fraction(9, 5 * 100)
check(be_err == Fraction(9, 500), "BE error <= 9/500")
tail = phi_bound - be_err
check(tail == Fraction(13921, 48000), "pair tail >= 13921/48000")
p_good = Fraction(3, 4) - Fraction(2, 1000)
check(p_good == Fraction(187, 250), "P(good) >= 187/250")
p_fail = p_good * tail
check(p_fail == Fraction(2603227, 12000000), "P(fail) >= 2603227/12000000")
check(p_fail > Fraction(1, 8), "P(fail) > 1/8 (contradicts success >= 7/8)")

# [D] good-reads events.
# Gap event: P <= 2000L/(n g^2) <= 50000 L b_max^2/(9n) <= 1/4
# when n >= 22224 L b^2 (b_max <= b).
check(9 * 22224 == 200016 >= 200000, "gap event: 50000/(9*22224) <= 1/4")
# Scale events: P(S_tot <= ES/2) <= 93312000000000/(nL) <= 1/1000
# when n >= 22224 L b^2 >= 22224 L and L >= 10^8.
check(500 * 432000 ** 2 == 93312000000000, "scale-event numerator 500*432000^2")
check(93312000000000 * 1000 <= 22224 * 10 ** 16,
      "scale event <= 1/1000 at nL >= 22224 * 10^16")

# [E] comparability: sigma_+^2/sigma_-^2 <= 2 (1 + 216000/L) <= 9/4.
ratio2 = 2 * (1 + Fraction(216000, 10 ** 8))
check(ratio2 == Fraction(250540, 125000), "comparability ratio at L=10^8")
check(ratio2 <= Fraction(9, 4), "ratio <= (3/2)^2 at L >= 10^8")

# [F] K = 13: gap <= 1/b_min <= 2/b_max <= (10/3) g, so on the good
# event hat_gap <= gap + g <= (13/3) g and Theta_D <= (13/3) g /
# sigma_- <= (13/2)(g/sigma_+) <= 1/2. sigma_+^2 <= 169 * 36/(25 b^2).
check(Fraction(13, 3) * Fraction(3, 2) / 13 == Fraction(1, 2),
      "Theta_D <= 1/2 at K=13")
check(Fraction(169 * 36, 25) == Fraction(6084, 25),
      "169 * 36/25 = 6084/25")

# [G] work algebra.
rate = Fraction(6084, 25) * 216000  # (1-p)/p <= rate * n/(bL)
check(rate == 52565760, "(1-p)/p coefficient 52565760")
denom = 52565760 * 216000
check(denom == 11354204160000, "n denominator 11354204160000")
K0 = denom * 15000
check(K0 == 170313062400000000, "K0 = 11354204160000 * 15000")

# [H] consequence threshold with R = C*C_W/b, ln R <= 60,
# ln(2^64) <= 64 * 7/10 = 448/10; need
# 2^64 > K0 * (3 + 448/10 + 60) + 216000.
rhs = K0 * (3 + Fraction(448, 10) + 60) + 216000
check(Fraction(2 ** 64) > rhs, "2^64 excludes L >= 2^64 R at ln R <= 60")
# The old 2^58 multiple does not suffice at the new constants (R=1):
rhs58 = K0 * (3 + Fraction(58 * 7, 10)) + 216000
check(Fraction(2 ** 58) <= rhs58, "2^58 insufficient at repaired constants")
check(Fraction(69, 100) < Fraction(7, 10), "ln2 bracket 69/100 < 7/10")
check(216000 * 2 == 432000, "p <= 1/2 iff L >= 432000 C_W")

# [I] audit counterexample: Bin(1,1/100), 25 p (1-p) < (1-p)^2.
p = Fraction(1, 100)
check(25 * p * (1 - p) == Fraction(2475, 10000), "25p(1-p) = 2475/10000")
check((1 - p) ** 2 == Fraction(9801, 10000), "(1-p)^2 = 9801/10000")
check(25 * p * (1 - p) < (1 - p) ** 2, "5-sigma threshold inside support")

# [J] balanced partition: sizes floor/ceil of avg, ratio <= 2.
for bmax in range(1, 200):
    bmin = bmax - 1 if bmax >= 2 else 1
    if bmax >= 2:
        check(2 * bmin >= bmax, f"b_min >= b_max/2 at b_max={bmax}")
check(216000 * 10 ** 4 == 2160000000, "H-MU sufficient scale 216000*10^4")

print(f"OK: all x10-r1-psk-fix checks passed ({CHECKS} checks)")
print(f"derived: tail={tail}, P(fail)>={p_fail}, denom={denom}, K0={K0}")
