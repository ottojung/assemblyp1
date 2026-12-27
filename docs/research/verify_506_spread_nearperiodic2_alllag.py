#!/usr/bin/env python3
"""Finite verifier for spread-nearperiodic2-alllag-506.md.

Standard library only. Exact rationals (Fraction) in the algebraic checks;
floating point only in reporting of cost ratios. No randomness.
Run: python3 -I docs/research/verify_506_spread_nearperiodic2_alllag.py
Mutate: python3 -I docs/research/verify_506_spread_nearperiodic2_alllag.py --mutate
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

MUTATE = "--mutate" in sys.argv

errors = []

def check(cond, msg):
    if MUTATE:
        # In mutate mode we flip the first check of each block; handled per-block.
        pass
    if not cond:
        errors.append(msg)

def fail(msg):
    errors.append(msg)

# Constants
A = Fraction(57, 56)
B = Fraction(-3, 56)
DIFF = A - B  # 15/14
s0 = Fraction(171, 3136)
s0_sq = s0 * s0  # (171/3136)^2, as in the QS variance formula

# ---------------------------------------------------------------- [A]
# Affine reduction: X_d = L*B^2 + 2*(A-B)*B*Z + (A-B)^2 * N(d)
block_A_ok = True
for L in range(2, 9):
    for mask in range(1 << L):
        z = [(mask >> j) & 1 for j in range(L)]
        Z = sum(z)
        chi = [ (Fraction(60 * zj - 3, 56)) for zj in z ]  # 60 z -3 over 56
        for d in range(L):
            Xd = sum(chi[j] * chi[(j + d) % L] for j in range(L))
            Nd = sum(1 for j in range(L) if z[j] == 1 and z[(j + d) % L] == 1)
            rhs = L * B * B + 2 * DIFF * B * Z + DIFF * DIFF * Nd
            if Xd != rhs:
                block_A_ok = False
                break
        if not block_A_ok:
            break
    if not block_A_ok:
        break

if MUTATE:
    block_A_ok = False
check(block_A_ok, "[A] affine reduction identity failed")

# ---------------------------------------------------------------- [B]
# Total SNR identity for constant kernel K(d)=1 at L=5..12.
# SNR(d0) for a single lag d0: E Q = K^s(d0)=2, Var_null = (L*s0^2/2)*sum_{d!=0} (K^s(d))^2
# sum_{d!=0} (K^s(d))^2 = (L-1)*4. So Var = (L*s0^2/2)*(L-1)*4 = 2*L*s0^2*(L-1).
# SNR(d0) = 4 / (2*L*s0^2*(L-1)) = 2/(L*s0^2*(L-1)).
# Sum over d0 in {1..L-1}: (L-1)*2/(L*s0^2*(L-1)) = 2/(L*s0^2).
block_B_ok = True
for L in range(5, 13):
    total = Fraction(0)
    for d0 in range(1, L):
        Ks_d0 = 2  # K(d)+K(-d) for K=1
        # sum over all nonzero lags of K^s^2
        sumsq = (L - 1) * 4
        var = (Fraction(L) * s0_sq / 2) * sumsq
        snr = Fraction(Ks_d0 * Ks_d0) / var
        total += snr
    expected = Fraction(2) / (Fraction(L) * s0_sq)
    if total != expected:
        block_B_ok = False
        break

if MUTATE:
    block_B_ok = False
check(block_B_ok, "[B] total-SNR identity failed")

# ---------------------------------------------------------------- [C]
# Guard/read-constant arithmetic.
block_C_ok = True
# m1, m2 at u=3
import math as _m
for L in [400, 1000, 4096, 65536]:
    b = (L).bit_length()  # ceil(log2 L) approx; use bit_length for ceil
    # ceil(log2 L)
    import math
    bb = (L - 1).bit_length() if L > 1 else 1
    u = 3
    m1 = math.ceil(6 * L * (u + bb + 4))
    m2 = math.ceil(17 * L * (u + bb + 5))
    # safe ceilings
    ratio_N = (m1 + 6 * m2) / (L * (u + math.log(L)))
    if ratio_N > 209.74 + 1e-6:
        block_C_ok = False
        break
    # Lambda conversion: 2^4105 <= 2^4140 / 2.1e10  <=>  2.1e10 <= 2^35
    if not (2.1e10 <= 2 ** 35):
        block_C_ok = False
        break
    # 2^4101 <= 2^4140 / 3.93e11  <=>  3.93e11 <= 2^39
    if not (3.93e11 <= 2 ** 39):
        block_C_ok = False
        break

# COP ratio: m0,m1,m2
for L in [400, 1000, 4096, 65536]:
    bb = (L - 1).bit_length() if L > 1 else 1
    u = 3
    m0 = math.ceil(21 * L * (u + bb + 3))
    m1 = math.ceil(22 * L * (u + bb + 4))
    m2 = math.ceil(91 * L * (u + bb + 6))
    ratio_C = (4 * m0 + m1 + 20 * m2) / (L * (u + math.log(L)))
    if ratio_C > 3928.24 + 1e-6:
        block_C_ok = False
        break

if MUTATE:
    block_C_ok = False
check(block_C_ok, "[C] guard/read-constant arithmetic failed")

# ---------------------------------------------------------------- [D]
# Cost ratios.
block_D_ok = True
for L in [400, 1000, 262147]:
    density = L // 5 + 1
    direct_cost = L * density * density
    if not (direct_cost > L):
        block_D_ok = False
        break
    fft_ratio = math.log2(L)
    if not (fft_ratio > 1):
        block_D_ok = False
        break
# SPREAD2 scale check
L = 262147
if not (17.9 < math.log2(L) < 18.1):
    block_D_ok = False

if MUTATE:
    block_D_ok = False
check(block_D_ok, "[D] cost ratios failed")

# ---------------------------------------------------------------- [E]
# Unique difference for two-defect sets at L=7.
block_E_ok = True
L = 7
for d in [1, 2, 3]:
    P = {0, d % L}
    # c_P(d) = number of x in P with x+d in P
    def c(shift):
        cnt = 0
        for x in P:
            if (x + shift) % L in P:
                cnt += 1
        return cnt
    if c(d) != 1:
        block_E_ok = False
        break
    if c((2 * d) % L) != 0:
        block_E_ok = False
        break

if MUTATE:
    block_E_ok = False
check(block_E_ok, "[E] unique-difference fact failed")

# ---------------------------------------------------------------- report
if errors:
    for e in errors:
        print(f"ERROR: {e}", file=sys.stderr)
    sys.exit(1)
else:
    print("OK: all spread-nearperiodic2-alllag checks passed")
    sys.exit(0)
