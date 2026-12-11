#!/usr/bin/env python3
"""Finite exact checks for the B = L upper-bound concentration assembly (#506).

Standard library only. Exact `Fraction` arithmetic except where a check is
explicitly labelled numeric (float). These checks support the constants in
`AssemblyP1/Noisy5BLUpperConcentration.lean`; they do not replace the Lean
proofs.

Run: python3 docs/research/verify_506_bl_upper_concentration.py
"""
from fractions import Fraction
import math

checks = 0


def ok(cond, msg):
    global checks
    checks += 1
    if not cond:
        raise AssertionError(f"FAILED: {msg}")


# --- Channel moments at epsilon = 1/20 (exact) ---
def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def M(a, b):
    return Fraction(59, 56) if a == b else Fraction(-1, 56)


for c in range(4):
    for a in range(4):
        e1 = sum(K(c, y) * M(a, y) for y in range(4))
        assert e1 == (Fraction(1) if c == a else Fraction(0)), (c, a, e1)
        e2 = sum(K(c, y) * M(a, y) ** 2 for y in range(4))
        assert e2 == (Fraction(3307, 3136) if c == a else Fraction(59, 3136)), (c, a, e2)
        checks += 2
print("[ok] channel moments: E[M]=1[c=a], E[M^2]=3307/3136 resp. 59/3136 (exact)")

# --- Bernstein constants (exact) ---
alpha = Fraction(59, 56)
B1 = alpha ** 9
V9 = 81 * alpha ** 18
CB = 8 * V9 + Fraction(8, 3) * B1
ok(8 * CB <= 14000, "8*C_B <= 14000")
print(f"[ok] Bernstein constant: 8*C_B = {float(8 * CB):.2f} <= 14000 (exact)")

# --- Query count (exact) ---
def Qcnt(L):
    return sum(4 ** r * L ** (r - 1) for r in range(1, 10))


for L in range(2, 200):
    q = Qcnt(L)
    ok(q <= 9 * 4 ** 9 * L ** 8, f"Qcnt bound L={L}")
    ok(2 * q <= 2 ** 23 * L ** 8, f"2Q <= 2^23 L^8 L={L}")
    ok(q > 0, f"Qcnt pos L={L}")
print("[ok] Qcnt(L) <= 9*4^9*L^8 and 2Q <= 2^23*L^8 for 2<=L<200 (exact)")

# --- Log-threshold algebra: exact constant part ---
# ln 2 < 0.7 (surrogate 7/10): 23*ln2 <= 16.1 <= 7.3*3 <= 7.3*t for t >= 3.
ok(Fraction(23 * 7, 10) <= Fraction(73, 10) * 3, "23*0.7 <= 7.3*3")
print("[ok] 23*(7/10) = 16.1 <= 21.9 = 7.3*3 (exact surrogate arithmetic)")

# numeric (float, labelled): ln(2Q) + t*ln2 <= 8*(t + ln L) on a grid
for L in [2, 3, 5, 10, 100, 10 ** 6]:
    for t in [3.0, 4.0, 10.0, 100.0]:
        lhs = math.log(2 * Qcnt(L)) + t * math.log(2)
        rhs = 8 * (t + math.log(L))
        ok(lhs < rhs, f"log threshold grid L={L} t={t}")
print("[ok] numeric (float): ln(2Q)+t*ln2 < 8(t+lnL) on grid")

# --- X >= 6 and ceil rounding (exact) ---
for L in range(2, 500):
    for tnum in range(30, 600, 10):  # t >= 3 in tenths
        # X >= L*t >= 2*3 = 6 since ln L >= 0
        ok(L * Fraction(tnum, 10) >= 6, f"X>=6 surrogate L={L} t={tnum}")
print("[ok] X = L(t+lnL) >= 6 surrogate on grid (exact)")

def ceil_frac(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


for num in range(6, 400):
    for den in [1, 2, 3, 7, 10]:
        X = Fraction(num, den)
        if X < 6:
            continue
        ok(Fraction(ceil_frac(14000 * X)) <= 15000 * X, f"ceil grid X={X}")
print("[ok] ceil(14000 X) <= 15000 X for rational X >= 6 (exact grid)")

# --- Rounding recovery (exact) ---
def round_half_up(x: Fraction) -> int:
    return math.floor(x + Fraction(1, 2))


samples = 0
for L in range(2, 30):
    for D in range(0, L + 1):
        for k in range(-2, 3):
            # avg = D/L + k/(3L)  =>  |L*avg - D| = |k|/3 < 1/2 for |k|<=1
            if abs(k) > 1:
                continue
            avg = Fraction(D, L) + Fraction(k, 3 * L)
            x = L * avg
            ok(abs(x - D) < Fraction(1, 2), "rounding hypothesis")
            ok(round_half_up(x) == D, f"round recovery L={L} D={D} k={k}")
            samples += 1
print(f"[ok] rounding recovery on {samples} exact rational samples")

print(f"OK: {checks} checks passed")
