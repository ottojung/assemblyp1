#!/usr/bin/env python3
"""Finite exact checks for the per-query Bernstein tail (#506, B = L at 5% noise).

Standard library only. Exact `Fraction` arithmetic except where a check is
explicitly labelled numeric (float). These checks support the constants and
the exponent identity in `AssemblyP1/Noisy5BLTail.lean` and the statistic
bounds in `AssemblyP1/Noisy5BLStatistic.lean`; they do not replace the Lean
proofs.

Run: python3 docs/research/verify_506_noisy5_bl_upper_tail.py
"""
from fractions import Fraction
import math

checks = 0


def ok(cond, msg):
    global checks
    checks += 1
    if not cond:
        raise AssertionError(f"FAILED: {msg}")


# --- Audited constants at epsilon = 1/20: alpha = 59/56, B1, V9, CB (exact) ---
alpha = Fraction(59, 56)
B1 = alpha ** 9
V9 = 81 * alpha ** 18
CB = 8 * V9 + Fraction(8, 3) * B1
ok(B1 > 0, "B1 > 0")
ok(V9 > 0, "V9 > 0")
ok(8 * CB <= 14000, "8*C_B <= 14000")
print(f"[ok] constants: B1 = {float(B1):.6f}, V9 = {float(V9):.4f}, "
      f"8*C_B = {float(8 * CB):.2f} <= 14000 (exact)")

# --- Per-query exponent identity (exact):
# n*eps^2/(2*sig2 + 2*M*eps/3) = n/(CB*L) at eps = 1/(2L), M = 2*B1, sig2 = V9/L.
for L in (2, 3, 5, 8, 9, 16, 100):
    eps = Fraction(1, 2 * L)
    M = 2 * B1
    sig2 = V9 / L
    for n in (1, 7, 1000 * L):
        lhs = n * eps * eps / (2 * sig2 + 2 * M * eps / 3)
        rhs = Fraction(n, 1) / (CB * L)
        ok(lhs == rhs, f"exponent identity at L={L}, n={n}")
print("[ok] per-query exponent identity "
      "n*eps^2/(2*sig2+2*M*eps/3) = n/(C_B*L) on finite grid (exact)")

# --- Statistic bounds (exact): |T| <= alpha^r <= B1 and r^2*alpha^(2r) <= V9
# for every order 1 <= r <= 9.
for r in range(1, 10):
    ok(alpha ** r <= B1, f"alpha^{r} <= B1")
    ok(Fraction(r * r) * alpha ** (2 * r) <= V9, f"r^2*alpha^(2r) <= V9 at r={r}")
print("[ok] statistic bounds alpha^r <= B1 and r^2*alpha^(2r) <= V9 for r=1..9 (exact)")

# --- Query index cardinality (exact integers): for order R, offsets are
# injective with t0 = 0, so there are 4^R * (L-1)(L-2)...(L-R+1) queries;
# this is at most 4^R * L^(R-1), and summing R=1..9 gives Qcnt L.
def falling(n, k):
    out = 1
    for j in range(k):
        out *= n - j
    return out

for L in range(1, 7):
    actual = sum(4 ** R * falling(L - 1, R - 1) for R in range(1, 10))
    bound = sum(4 ** R * L ** (R - 1) for R in range(1, 10))
    ok(actual <= bound, f"query index count <= Qcnt at L={L}")
print("[ok] query index count <= Qcnt L for L=1..6 (exact integers)")

# --- Bennett auxiliary inequality (numeric spot checks, labelled):
# (1+x)*ln(1+x) - x >= x^2/(2+2x/3) for x > 0.
for x in (0.001, 0.01, 0.05, 0.1, 0.5, 1.0, 2.0, 5.0):
    lhs = (1 + x) * math.log(1 + x) - x
    rhs = x * x / (2 + 2 * x / 3)
    ok(lhs + 1e-15 >= rhs, f"Bennett aux at x={x}")
print("[ok] Bennett auxiliary inequality on spot grid (numeric float)")

# --- Pade denominator identity behind aux_g_nonneg (exact):
# (1+y/3)^3 = 1 + y + y^2/3 + y^3/27.
for y in (Fraction(0), Fraction(1, 7), Fraction(1, 2), Fraction(2), Fraction(11, 3)):
    lhs = (1 + y / 3) ** 3
    rhs = 1 + y + y * y / 3 + y * y * y / 27
    ok(lhs == rhs, f"Pade cube identity at y={y}")
print("[ok] Pade identity (1+y/3)^3 = 1+y+y^2/3+y^3/27 on finite grid (exact)")

# --- Bernstein exponent is a genuine (nontrivial) tail on the grid (numeric):
# exp(-n/(CB*L)) < 1 for n, L >= 1.
for L in (2, 8, 100):
    for n in (1, 100, 14000 * L):
        ok(0 < math.exp(-n / (float(CB) * L)) < 1, f"tail nontrivial at L={L}, n={n}")
print("[ok] exp(-n/(C_B*L)) in (0,1) on finite grid (numeric float)")

print(f"all {checks} finite checks passed")
