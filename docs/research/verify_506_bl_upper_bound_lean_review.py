#!/usr/bin/env python3
"""Independent finite checks for the review of the 5% `B = L` upper-bound
concentration assembly (`AssemblyP1/Noisy5BLUpperConcentration.lean`, issue
#506 milestone 3).

These are finite exact-arithmetic supplements to the independent review
note `noisy5-bl-upper-bound-lean-review-506.md`. They do not check the Lean
proofs; the general statements are the kernel-checked theorems. They are
written independently of the shipped
`docs/research/verify_506_bl_upper_concentration.py` (no import) and re-check
the constants and finite grids cited in the review.

Exact `Fraction` arithmetic except where a check is explicitly labelled
numeric (float).

Run from the repository root:
    python3 docs/research/verify_506_bl_upper_bound_lean_review.py
"""
from fractions import Fraction as F
import math

checks = 0


def ok(cond, msg):
    global checks
    checks += 1
    if not cond:
        raise AssertionError("FAILED: " + msg)


# --- Channel moments at epsilon = 1/20 (exact) ---
def K(a, b):
    return F(19, 20) if a == b else F(1, 60)


def M(a, b):
    return F(59, 56) if a == b else F(-1, 56)


for c in range(4):
    for a in range(4):
        e1 = sum(K(c, y) * M(a, y) for y in range(4))
        ok(e1 == (F(1) if c == a else F(0)), f"E[M] c={c} a={a}")
        e2 = sum(K(c, y) * M(a, y) ** 2 for y in range(4))
        ok(e2 == (F(3307, 3136) if c == a else F(59, 3136)),
           f"E[M^2] c={c} a={a}")
        checks += 2
print("[ok] channel moments: E[M]=1[c=a], E[M^2]=3307/3136 resp. 59/3136 (exact)")

# --- Bernstein constants (exact) ---
alpha = F(59, 56)
B1 = alpha ** 9
V9 = 81 * alpha ** 18
CB = 8 * V9 + F(8, 3) * B1
ok(8 * CB <= 14000, "8*C_B <= 14000")
ok(8 * CB > F(13296, 1), "8*C_B > 13296 (sanity on magnitude)")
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
ok(F(23 * 7, 10) <= F(73, 10) * 3, "23*0.7 <= 7.3*3 (repairs the note's 15.4 -> 15.5)")
print("[ok] 23*(7/10) = 16.1 <= 21.9 = 7.3*3 (exact surrogate arithmetic)")

# numeric (float, labelled): ln(2Q) + t*ln2 <= 8*(t + ln L) on a grid
for L in [2, 3, 5, 10, 100, 10 ** 6]:
    for t in [3.0, 4.0, 10.0, 100.0]:
        lhs = math.log(2 * Qcnt(L)) + t * math.log(2)
        rhs = 8 * (t + math.log(L))
        ok(lhs < rhs, f"log threshold grid L={L} t={t}")
print("[ok] numeric (float, labelled): ln(2Q)+t*ln2 < 8(t+lnL) on grid")

# --- X >= 6 and ceil rounding (exact) ---
for L in range(2, 500):
    for tnum in range(30, 600, 10):  # t >= 3 in tenths
        ok(L * F(tnum, 10) >= 6, f"X>=6 surrogate L={L} t={tnum}")
print("[ok] X = L(t+lnL) >= 6 surrogate on grid (exact)")


def ceil_frac(x: F) -> int:
    return -((-x.numerator) // x.denominator)


for num in range(6, 400):
    for den in [1, 2, 3, 7, 10]:
        X = F(num, den)
        if X < 6:
            continue
        ok(F(ceil_frac(14000 * X)) <= 15000 * X, f"ceil grid X={X}")
print("[ok] ceil(14000 X) <= 15000 X for rational X >= 6 (exact grid)")

# --- Rounding recovery (exact) ---
def round_half_up(x: F) -> int:
    return math.floor(x + F(1, 2))


samples = 0
for L in range(2, 30):
    for D in range(0, L + 1):
        for k in (-1, 0, 1):
            # avg = D/L + k/(3L)  =>  |L*avg - D| = |k|/3 < 1/2
            avg = F(D, L) + F(k, 3 * L)
            x = L * avg
            ok(abs(x - D) < F(1, 2), "rounding hypothesis")
            ok(round_half_up(x) == D, f"round recovery L={L} D={D} k={k}")
            samples += 1
print(f"[ok] rounding recovery on {samples} exact rational samples")

print(f"OK: {checks} checks passed")
