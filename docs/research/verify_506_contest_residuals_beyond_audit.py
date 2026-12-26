#!/usr/bin/env python3
"""Finite audit checks for contest-residuals-beyond-506-review.md (#506).

Confirms arithmetic identities cited by the audit (not a replacement for the
target verifier). Prints OK on success. --mutate flips one boundary.
"""
from math import ceil, log, sqrt, isqrt
from fractions import Fraction as Fr
import sys

MUTATE = "--mutate" in sys.argv
N = 0
FAILS = []


def check(cond, msg):
    global N
    N += 1
    if not cond:
        FAILS.append(msg)


def maybe(x):
    return x + 1.0 if MUTATE else x


LN2 = 0.6931471805599453
LN1F = 1.255
R = lambda k: 4.02 / LN2 + 42 + 6 * log(k, 2)

# R(k) / L_cp numbers (cross-check)
check(abs(R(39) - 79.5120) < 0.01, "R(39)")
check(abs(R(46) - 80.9410) < 0.01, "R(46)")
C_family = 18 * (2 ** 4140) + 1
for k, expect in ((39, 4137.857), (46, 4137.831)):
    val = 4140 + log(18 / R(k), 2)
    check(abs(val - maybe(expect)) < 0.01, f"L_cp family exponent k={k}")

# tau_*, d_log
d_log = lambda L: log(L / 0.40) / LN1F
tau_star = lambda L: ceil((log(2.5 * L) + log(8.7 * L)) / LN1F)
check(tau_star(64) == 10, "tau*(64)")
check(tau_star(10 ** 6) == 25, "tau*(10^6)")
check(d_log(10 ** 6) < 12, "d_log(10^6)")

# F1: symbolic N bound under R2. For L >= 5.5e8 and k <= g0 < sqrt(L/5.5e8),
# (k-1)/L < 1/sqrt(5.5e8*L) <= 1/sqrt(5.5e8*5.5e8) < 2e-9.
bound = 1.0 / sqrt(5.5e8 * 5.5e8)
check(bound < 2e-9, "F1 bound at minimal L")
check(bound > 1.81e-9, "F1 bound lower sanity")
# algebraic: for every L >= 5.5e8*g0^2, g0>=1 integer
for g0 in (1, 2, 3, 10, 1000):
    Lmin = 5.5e8 * g0 * g0
    # worst k is g0
    check((g0 - 1) / Lmin < maybe(2e-9) + 1e-15, f"F1 worst-case g0={g0}")
    # sample larger L
    for L in (Lmin, Lmin * 1.01, Lmin * 100, Lmin + 12345):
        k_worst = g0
        if L >= 5.5e8 * g0 * g0:
            check((k_worst - 1) / L < 2e-9 + 1e-12, f"F1 L={L} g0={g0}")

# g0=1 regime: L < 2.2e9 => sqrt(L/5.5e8) < 2
check(sqrt(2.2e9 / 5.5e8) == 2.0, "g0 boundary exact")
for L in (2, 10**6, 2.2e9 - 1):
    check(sqrt(L / 5.5e8) < 2.0, f"g0=1 regime L={L}")
check(sqrt(2.2e9 / 5.5e8) >= 2.0, "g0 boundary at 2.2e9")

# spread bound
for g0 in (1, 2, 5):
    val = 2.1e7 * g0 * g0 * (1 - 2e-9) - 1
    check(val >= 2.09e7 * g0 * g0, f"spread >=2.09e7*g0^2 g0={g0}")
    if g0 == 1:
        check(val > 2.09e7, "spread g0=1 > 2.09e7")

# beta threshold implication: beta^ > 0.405 and |beta^-beta|<=0.005 => beta>0.40
# (logical identity check)
check(0.405 - 0.005 == 0.40, "beta implication")

# N1: equal (L-1)-law means g0 >= L => L*lcm^2/B^4 <= L*(g0*B)^? use simpler: if g0>=L then L*lcm^2/B^4 <= L*(L*B)^2? No.
# Better: g0>=L and g0 divides L => g0==L. Then lcm = L*B/g0 = B. So L*lcm^2/B^4 = L*B^2/B^4 = L/B^2 <= 1/L since B>=L.
for L in (3, 10, 100, 10**6):
    B = L + 1  # example B>L
    g0 = L
    lcm = L * B // g0
    check(lcm == B, f"N1 lcm L={L}")
    val = Fr(L * lcm * lcm, B**4)
    check(val <= Fr(1, L), f"N1 R2 fails L={L}")

# SEP* SEP containment numeric anchors (from logsep): tau_* <= tau_0 for sample
tau0 = lambda L: ceil(sqrt(max(0.0, 2*L*log(16.2*L))))
for L in (2, 7, 64, 10**6):
    check(d_log(L) >= 0, f"d_log nonneg L={L}")
    check(tau_star(L) >= 1, f"tau*>=1 L={L}")
    # tau_* <= tau_0 for L>=7 (known from logsep note)
    if L >= 64:
        check(tau_star(L) <= tau0(L), f"tau* <= tau0 L={L}")

if MUTATE:
    if FAILS:
        print("MUTATION FAIL")
        sys.exit(1)
    print("MUTATION UNDETECTED")
    sys.exit(0)

if FAILS:
    print("FAIL", len(FAILS), "first:", FAILS[0])
    sys.exit(1)
print(f"OK: {N} checks passed")
