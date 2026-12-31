#!/usr/bin/env python3
"""Independent audit verifier for spreadnearperiodic5-mingap-obstruction-506-audit.md.

Checks the core claims audited for commit 0bb81c0f4 (min-gap obstruction note).
Standard library only. Exact integer/rational arithmetic; no randomness.
Run: python3 -I docs/research/verify_506_spreadnearperiodic5_mingap_audit.py
Mutate: python3 -I docs/research/verify_506_spreadnearperiodic5_mingap_audit.py --mutate
"""
from __future__ import annotations

import sys
from fractions import Fraction

MUTATE = "--mutate" in sys.argv

errors = []


def check(cond, msg):
    if not cond:
        errors.append(msg)


def positions_of(z):
    return [i for i, v in enumerate(z) if v == 1]


def gaps_circular(z):
    pos = positions_of(z)
    Z = len(pos)
    if Z <= 1:
        return []
    L = len(z)
    gaps = []
    for i in range(Z):
        j = (i + 1) % Z
        if j == 0:
            gaps.append(L - pos[i] + pos[j])
        else:
            gaps.append(pos[j] - pos[i])
    return gaps


def g_min(z):
    gs = gaps_circular(z)
    return min(gs) if gs else None


def N_d(z, d):
    L = len(z)
    return sum(1 for j in range(L) if z[j] == 1 and z[(j + d) % L] == 1)


def d_first(z):
    L = len(z)
    for d in range(1, L):
        if N_d(z, d) > 0:
            return d
    return None


def one_pass_g_min(z):
    L = len(z)
    first = prev = best = None
    for i, v in enumerate(z):
        if v != 1:
            continue
        if first is None:
            first = i
        if prev is not None:
            gap = i - prev
            best = gap if best is None else min(best, gap)
        prev = i
    if first is None or prev is None or prev == first:
        return None
    wrap = L - prev + first
    return wrap if best is None else min(best, wrap)


# ---------------------------------------------------------------- [A]
# MG-1: one-pass == gap-min == first nonzero lag.
block_A_ok = True
for L in range(2, 11):
    for mask in range(1 << L):
        z = [(mask >> j) & 1 for j in range(L)]
        gm = g_min(z)
        op = one_pass_g_min(z)
        df = d_first(z)
        if (gm != op) or (gm != df):
            block_A_ok = False
            break
    if not block_A_ok:
        break
for L, ones in [(20, [0, 5, 10]), (21, [0, 1, 7, 8, 14, 15]), (64, list(range(0, 64, 3))), (100, [0, 37]), (101, [0, 50])]:
    z = [0] * L
    for i in ones:
        z[i % L] = 1
    if not (g_min(z) == one_pass_g_min(z) == d_first(z)):
        block_A_ok = False
        break
if MUTATE:
    block_A_ok = False
check(block_A_ok, "[A] MG-1 min-gap/one-pass/first-nonzero identity failed")


# ---------------------------------------------------------------- [B]
# MG-2: gaps sum to L and min gap <= floor(L/Z).
block_B_ok = True
for L in range(2, 11):
    for mask in range(1 << L):
        z = [(mask >> j) & 1 for j in range(L)]
        gs = gaps_circular(z)
        Z = sum(z)
        if Z <= 1:
            if gs != [] or g_min(z) is not None:
                block_B_ok = False
                break
        else:
            if sum(gs) != L or min(gs) < 1 or min(gs) > L // Z:
                block_B_ok = False
                break
    if not block_B_ok:
        break
if MUTATE:
    block_B_ok = False
check(block_B_ok, "[B] MG-2 pigeonhole cap / gap-sum failed")


# ---------------------------------------------------------------- [C]
# MG-3: E[Z] formula and deterministic cap.
block_C_ok = True
for L in [100, 400, 1000, 4096]:
    for f in [0, 1, 2, L // 20, L // 8]:
        if f > L:
            continue
        EZ = (L - f) * Fraction(1, 20) + f * Fraction(19, 20)
        if EZ != Fraction(L, 20) + Fraction(9 * f, 10):
            block_C_ok = False
            break
        if EZ < Fraction(L, 20):
            block_C_ok = False
            break
    if not block_C_ok:
        break
# Deterministic implication: for integer Z >= 2 and Z >= L/20, floor(L/Z) <= 20.
for L in [40, 60, 80, 100, 400, 1000]:
    threshold = (L + 19) // 20  # ceil(L/20)
    if threshold < 2:
        block_C_ok = False
        break
    if L // threshold > 20:
        block_C_ok = False
        break
    # witness: evenly spaced Z=threshold marks
    Z = threshold
    step = L // Z
    ones = [i * step for i in range(Z)]
    z = [0] * L
    for i in ones:
        z[i] = 1
    gm = g_min(z)
    if gm is None or gm > 20 or sum(z) < L / 20:
        block_C_ok = False
        break
# Edge-case caveat (R-MINGAP-A2): for L=20 the literal note condition Z>=L/20
# allows Z==1, where g_min is undefined; the intended/used regime is Z>=2.
# This does not affect the d0>20 obstruction (which needs L>d0>20).
L = 20
z = [0] * L
z[0] = 1
if not (sum(z) == 1 and sum(z) >= L / 20 and g_min(z) is None):
    block_C_ok = False
# but Z>=2 restores the cap
z[1] = 1
if not (sum(z) == 2 and g_min(z) <= L // 2):
    block_C_ok = False
# Explicit noise-collision witness (high Z, true d0>20 present, min-gap is 1).
L = 100
d0 = 37
z = [0] * L
for i in [0, 1, 37, 50, 70]:
    z[i] = 1
if not (sum(z) >= L // 20 and g_min(z) == 1 and d0 > 20 and N_d(z, d0) >= 1 and g_min(z) != d0):
    block_C_ok = False
if MUTATE:
    block_C_ok = False
check(block_C_ok, "[C] MG-3 E[Z]/deterministic-cap/noise-collision witness failed")


# ---------------------------------------------------------------- [D]
# MG-4: first-nonzero scan returns min-gap; cannot identify d0>20 on high-Z.
block_D_ok = True
for L, ones, d0 in [
    (100, [0, 1, 37, 50, 70], 37),
    (400, [0, 1, 10, 30, 60, 90, 120, 137, 160, 190, 220, 250, 280, 310, 340, 360, 380, 390, 395, 398], 137),
    (120, [0, 1, 2, 45, 60, 90], 45),
]:
    z = [0] * L
    for i in ones:
        z[i % L] = 1
    gm = g_min(z)
    df = d_first(z)
    if gm != df or gm != 1 or d0 <= 20 or N_d(z, d0) < 1 or gm == d0:
        block_D_ok = False
        break
# high-Z deterministic obstruction witness
L = 200
d0 = 77
z = [0] * L
for i in list(range(0, 20)) + [77, 120, 150, 180]:
    z[i] = 1
if not (sum(z) >= L // 20 and g_min(z) <= 20 and g_min(z) != d0 and N_d(z, d0) >= 1):
    block_D_ok = False
if MUTATE:
    block_D_ok = False
check(block_D_ok, "[D] MG-4 first-nonzero/noise-collision/high-Z obstruction failed")


# ---------------------------------------------------------------- [E]
# R-MINGAP-A1 caveat: unordered gap multiset does NOT determine N(d).
block_E_ok = True
z1 = [1, 1, 1, 0, 1, 0]  # positions 0,1,2,4 ; gaps 1,1,2,2
z2 = [1, 1, 0, 1, 1, 0]  # positions 0,1,3,4 ; gaps 1,2,1,2
if sorted(gaps_circular(z1)) != sorted(gaps_circular(z2)):
    block_E_ok = False
# but ordered sequences differ / N(d) profiles differ
if gaps_circular(z1) == gaps_circular(z2):
    # they could be rotations; check profile instead
    pass
profile1 = [N_d(z1, d) for d in range(1, len(z1))]
profile2 = [N_d(z2, d) for d in range(1, len(z2))]
if profile1 == profile2:
    block_E_ok = False
# ordered gap sequence DOES determine z up to rotation (sanity)
# reconstruct from ordered gaps
def from_gaps(gaps):
    z = [0] * sum(gaps)
    pos = 0
    for g in gaps:
        z[pos] = 1
        pos += g
    return z

z1r = from_gaps(gaps_circular(z1))
# z1r should be a rotation of z1
if not any(z1r == [z1[(j - s) % len(z1)] for j in range(len(z1))] for s in range(len(z1))):
    block_E_ok = False
if MUTATE:
    block_E_ok = False
check(block_E_ok, "[E] R-MINGAP-A1 gap-multiset caveat / ordered-sequence sanity failed")


# ---------------------------------------------------------------- report
if errors:
    for e in errors:
        print(f"ERROR: {e}", file=sys.stderr)
    sys.exit(1)
print("OK: spreadnearperiodic5-mingap audit checks passed")
sys.exit(0)
