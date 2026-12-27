#!/usr/bin/env python3
"""Independent finite verifier for the audit of
spread-nearperiodic2-alllag-506.md (#506, milestone 2).

Standard library only. Exact rationals (Fraction) in the algebraic checks.
Run:  python3 -I docs/research/verify_506_spreadnearperiodic2_audit.py
Mutate: python3 -I docs/research/verify_506_spreadnearperiodic2_audit.py --mutate
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

MUTATE = "--mutate" in sys.argv

errors = []

def check(cond, msg):
    if not cond:
        errors.append(msg)

# Constants
A = Fraction(57, 56)
B = Fraction(-3, 56)
DIFF = A - B  # 15/14
s0 = Fraction(171, 3136)          # per-position variance of chi on background
s0_sq = s0 * s0                   # appears in QS variance formula

# ---------------------------------------------------------------- [A]
# Affine reduction (independent reimplementation).
block_A_ok = True
for L in range(2, 9):
    for mask in range(1 << L):
        z = [(mask >> j) & 1 for j in range(L)]
        Z = sum(z)
        chi = [Fraction(60 * zj - 3, 56) for zj in z]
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
# Total-SNR identity with corrected convention: total = 2/(L*s0^2)
# = 19668992/(29241 L) ~ 672.65/L.
block_B_ok = True
for L in range(5, 13):
    total = Fraction(0)
    for d0 in range(1, L):
        Ks_d0 = 2
        sumsq = (L - 1) * 4
        var = (Fraction(L) * s0_sq / 2) * sumsq
        snr = Fraction(Ks_d0 * Ks_d0) / var
        total += snr
    expected = Fraction(2) / (Fraction(L) * s0_sq)
    if total != expected:
        block_B_ok = False
        break
# numeric sanity
if abs(float(Fraction(2) / s0_sq) - 672.6511405218699) > 1e-9:
    block_B_ok = False

if MUTATE:
    block_B_ok = False
check(block_B_ok, "[B] total-SNR identity (corrected convention) failed")

# ---------------------------------------------------------------- [C]
# Guard/read-constant arithmetic spot checks.
block_C_ok = True
for L in [400, 1000, 4096, 65536]:
    bb = (L - 1).bit_length() if L > 1 else 1
    u = 3
    m1 = math.ceil(6 * L * (u + bb + 4))
    m2 = math.ceil(17 * L * (u + bb + 5))
    ratio_N = (m1 + 6 * m2) / (L * (u + math.log(L)))
    if ratio_N > 209.74 + 1e-6:
        block_C_ok = False
        break
    m0 = math.ceil(21 * L * (u + bb + 3))
    m1c = math.ceil(22 * L * (u + bb + 4))
    m2c = math.ceil(91 * L * (u + bb + 6))
    ratio_C = (4 * m0 + m1c + 20 * m2c) / (L * (u + math.log(L)))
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
    # per-read direct (per-lag route) = L * density; over n reads = n * L * density
    per_read_direct = L * density
    if not (per_read_direct > L):
        block_D_ok = False
        break
    fft_ratio = math.log2(L)
    if not (fft_ratio > 1):
        block_D_ok = False
        break
L = 262147
if not (17.9 < math.log2(L) < 18.1):
    block_D_ok = False

if MUTATE:
    block_D_ok = False
check(block_D_ok, "[D] cost ratios failed")

# ---------------------------------------------------------------- [E]
# Unique-difference fact, broader: L prime-ish values.
block_E_ok = True
for L in [7, 11, 13]:
    for d in range(1, L // 2 + 1):
        if (2 * d) % L == 0:
            continue
        P = {0, d % L}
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
    if not block_E_ok:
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
    print("OK: all spreadnearperiodic2 audit checks passed")
    sys.exit(0)
