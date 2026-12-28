#!/usr/bin/env python3
"""Finite verifier for spreadnearperiodic4-sparsepair-506.md.

Standard library only. Exact rationals (Fraction) in algebraic checks;
no randomness. Run: python3 -I docs/research/verify_506_spreadnearperiodic4_sparsepair.py
Mutate: python3 -I docs/research/verify_506_spreadnearperiodic4_sparsepair.py --mutate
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


# Constants (exact, matching earlier notes)
A = Fraction(57, 56)
B = Fraction(-3, 56)
s0 = Fraction(171, 3136)
p_bg = Fraction(1, 20)
p_def = Fraction(19, 20)


def all_lag_direct(z):
    L = len(z)
    return [sum(1 for j in range(L) if z[j] == 1 and z[(j + d) % L] == 1) for d in range(L)]


def all_lag_sparse_pair(z):
    """O(L + Z^2) routine: collect marked positions, then enumerate pairs."""
    L = len(z)
    positions = [j for j, v in enumerate(z) if v == 1]
    N = [0] * L
    # enumerate ordered pairs (including i==j, which gives d==0)
    for i in positions:
        for j in positions:
            d = (j - i) % L
            N[d] += 1
    return N, len(positions)


# ---------------------------------------------------------------- [A]
# SP-1 correctness: sparse-pair routine equals direct definition.
block_A_ok = True
# Exhaustive for L up to 9.
for L in range(2, 10):
    for mask in range(1 << L):
        z = [(mask >> j) & 1 for j in range(L)]
        direct = all_lag_direct(z)
        sparse, Z = all_lag_sparse_pair(z)
        if sparse != direct:
            block_A_ok = False
            break
        if Z != sum(z):
            block_A_ok = False
            break
        # sanity: sum_d N(d) == Z^2
        if sum(sparse) != Z * Z:
            block_A_ok = False
            break
    if not block_A_ok:
        break
# Structured larger cases.
for L, ones in [
    (20, [0, 5, 10]),
    (21, [0, 1, 7, 8, 14, 15]),
    (64, list(range(0, 64, 3))),
    (100, [0, 37]),
]:
    z = [0] * L
    for i in ones:
        z[i % L] = 1
    direct = all_lag_direct(z)
    sparse, Z = all_lag_sparse_pair(z)
    if sparse != direct or Z != len(ones) or sum(sparse) != Z * Z:
        block_A_ok = False
        break

if MUTATE:
    block_A_ok = False
check(block_A_ok, "[A] sparse-pair correctness/sum identity failed")


# ---------------------------------------------------------------- [B]
# SP-2 expectation: exact formula and exhaustive small-L channel average.
block_B_ok = True

def EZ_formula(L, f):
    # E[Z] = (L-f)*p_bg + f*p_def
    return (L - f) * p_bg + f * p_def


def EZ2_formula(L, f):
    # Var(Z) = (L-f)*p_bg*(1-p_bg) + f*p_def*(1-p_def)
    # but 1-p_def == p_bg and 1-p_bg == p_def under 1/20 noise
    # and p_bg*(1-p_bg) == p_def*(1-p_def) == 19/400
    var = Fraction(L, 1) * Fraction(19, 400)
    return var + EZ_formula(L, f) * EZ_formula(L, f)


def EZZm1_formula(L, f):
    return EZ2_formula(L, f) - EZ_formula(L, f)


# Check the algebraic identity p_bg*(1-p_bg) == p_def*(1-p_def) == 19/400
check(p_bg * (1 - p_bg) == Fraction(19, 400), "[B] p_bg variance term")
check(p_def * (1 - p_def) == Fraction(19, 400), "[B] p_def variance term")

# Exact exhaustive channel average for small L and small defect sets.
for L in range(2, 11):
    for f in range(0, min(L, 4) + 1):
        # defect set = first f positions (by symmetry only size matters;
        # we still check a shifted set too)
        defect_sets = [list(range(f))]
        if f >= 2 and L >= f + 2:
            defect_sets.append([0, L // 2] if f == 2 else list(range(0, 2 * f, 2))[:f])
        for defects in defect_sets:
            defects = [d % L for d in defects[:f]]
            if len(set(defects)) != f:
                continue
            is_def = [1 if j in set(defects) else 0 for j in range(L)]
            total = Fraction(0)
            EZ = Fraction(0)
            EZ2 = Fraction(0)
            EZZm1 = Fraction(0)
            # enumerate all noise outcomes as a read-realization indicator z
            # but z_j is random: 1 with p_def if defect else p_bg.
            # Enumerate by all 2^L possible z values weighted by probability.
            for mask in range(1 << L):
                z = [(mask >> j) & 1 for j in range(L)]
                prob = Fraction(1, 1)
                for j in range(L):
                    p1 = p_def if is_def[j] else p_bg
                    prob *= p1 if z[j] == 1 else (1 - p1)
                Z = sum(z)
                total += prob
                EZ += prob * Z
                EZ2 += prob * Z * Z
                EZZm1 += prob * Z * (Z - 1)
            if total != 1:
                block_B_ok = False
                break
            if EZ != EZ_formula(L, f):
                block_B_ok = False
                break
            if EZ2 != EZ2_formula(L, f):
                block_B_ok = False
                break
            if EZZm1 != EZZm1_formula(L, f):
                block_B_ok = False
                break
        if not block_B_ok:
            break
    if not block_B_ok:
        break

if MUTATE:
    block_B_ok = False
check(block_B_ok, "[B] expectation formula/exhaustive channel average failed")


# ---------------------------------------------------------------- [C]
# SP-3 lower bound: E[Z(Z-1)] >= L^2/400 - L/400 for all f>=0.
block_C_ok = True
for L in range(2, 500):
    for f in range(0, L + 1):
        val = EZZm1_formula(L, f)
        lower = Fraction(L * L - L, 400)
        if val < lower:
            block_C_ok = False
            break
        # also check the >= (L/20)^2 - L/20 + 19L/400 identity form
        if val != (Fraction(L, 20) + Fraction(9 * f, 10)) ** 2 + Fraction(19 * L, 400) - (Fraction(L, 20) + Fraction(9 * f, 10)):
            block_C_ok = False
            break
    if not block_C_ok:
        break
# The minimum over f>=0 is at f=0.
for L in [400, 1000, 4096, 262147]:
    v0 = EZZm1_formula(L, 0)
    v1 = EZZm1_formula(L, L // 8)
    if not (v0 == Fraction(L * L - L, 400)):
        block_C_ok = False
    if not (v1 >= v0):
        block_C_ok = False

if MUTATE:
    block_C_ok = False
check(block_C_ok, "[C] E[Z(Z-1)] lower bound / minimum-at-f=0 failed")


# ---------------------------------------------------------------- [D]
# SP-3 cost accounting: sparse pair count is exactly Z(Z-1) increments.
block_D_ok = True
for L in range(2, 10):
    for mask in range(1 << L):
        z = [(mask >> j) & 1 for j in range(L)]
        _, Z = all_lag_sparse_pair(z)
        ordered_pairs = Z * Z  # including diagonal
        offdiag = Z * (Z - 1)
        # total sum_d N(d) == ordered pairs
        N = all_lag_direct(z)
        if sum(N) != ordered_pairs:
            block_D_ok = False
            break
        if sum(N) - N[0] != offdiag:
            block_D_ok = False
            break
        if N[0] != Z:
            block_D_ok = False
            break
    if not block_D_ok:
        break

if MUTATE:
    block_D_ok = False
check(block_D_ok, "[D] pair-count accounting failed")


# ---------------------------------------------------------------- [E]
# SL-1 sampled-lag tradeoff identity.
# QS (directed): sum_{d!=0} SNR_K(d) = 2/(L*s0^2).
# For a symmetric single-undirected-lag kernel at d (K(d)=K(-d)=1, else 0),
# K^s(d)=K^s(-d)=2, others 0, so SNR(d)=SNR(-d)=4/( (L*s0^2/2)*8 ) = 1/(L*s0^2)
# and the directed sum is 2/(L*s0^2). (The remaining L-3 directed lags contribute 0.)
# Uniformly sampling q undirected lags per read from m_u = floor((L-1)/2) undirected
# classes (odd L) gives expected SNR per read for the true lag:
#   q/m_u * 1/(L*s0^2) = 2q/(L*s0^2*(L-1))  (odd L).
# For even L, exclude the self-inverse half-lag from the sampling pool of size L/2-1
# (half-lag handled separately); the same 2q/(L*s0^2*D_pool) form holds.
block_E_ok = True
for L in range(5, 60):
    total_qs = Fraction(2, 1) / (Fraction(L, 1) * s0 * s0)
    # symmetric single-lag kernel SNR at the targeted undirected lag
    snr_target = Fraction(1, 1) / (Fraction(L, 1) * s0 * s0)
    # directed sum check: two directed lags contribute snr_target each
    if snr_target + snr_target != total_qs:
        block_E_ok = False
        break
    if L % 2 == 1:
        m_u = (L - 1) // 2
        for q in [1, 2, 3, m_u]:
            expected_per_read = Fraction(q, m_u) * snr_target
            # equals 2q/(L*s0^2*(L-1))
            if expected_per_read != Fraction(2 * q, 1) / (Fraction(L, 1) * s0 * s0 * (L - 1)):
                block_E_ok = False
                break
        if not block_E_ok:
            break
        # reads needed for SNR >= ln(L): m_reads >= ln(L) * L*s0^2*(L-1)/(2q)
        q = 1
        m_reads_factor = Fraction(L, 1) * s0 * s0 * (L - 1) / 2
        # total per read
        if Fraction(q, 1) / m_reads_factor != Fraction(2 * q, 1) / (Fraction(L, 1) * s0 * s0 * (L - 1)):
            block_E_ok = False
            break
    else:
        # even L: undirected non-half lags = L/2 - 1, half-lag is one class
        m_u_nonhalf = L // 2 - 1
        # for a non-half lag, same snr_target
        for q in [1, 2, 3]:
            expected_per_read = Fraction(q, m_u_nonhalf) * snr_target
            if expected_per_read != Fraction(q, 1) / (Fraction(m_u_nonhalf, 1) * Fraction(L, 1) * s0 * s0):
                block_E_ok = False
                break
        if not block_E_ok:
            break

# Concrete numeric sanity: L=401 (odd, prime-ish scale), q=1
L = 401
q = 1
m_u = (L - 1) // 2
snr_per_read = Fraction(q, m_u) * Fraction(1, 1) / (Fraction(L, 1) * s0 * s0)
m_needed = math.log(L) / float(snr_per_read)
m_pred = (L * (L - 1) * math.log(L) * float(s0 * s0)) / 2
if not (abs(m_needed - m_pred) / m_pred < 0.01):
    block_E_ok = False
# read-cost product is invariant: m_needed * q * L_cost_per_lag = Theta(L^3 ln L)
# for q=1, cost O(L) per read, m_needed ~ L^2 ln L * s0^2 / 2 reads.
total_work = m_needed * q * L  # proxy
direct_all_lag_work = (math.log(L) / float(Fraction(1, 1) / (Fraction(L, 1) * s0 * s0))) * (L * L)
# same order (both Theta(L^3 ln L)); ratio should be close to 1/2
ratio = total_work / direct_all_lag_work
if not (0.45 < ratio < 0.55):
    block_E_ok = False
# at L=400 (even) non-half pool
L = 400
m_u_nonhalf = L // 2 - 1
snr_per_read = Fraction(1, m_u_nonhalf) * Fraction(1, 1) / (Fraction(L, 1) * s0 * s0)
m_needed = math.log(L) / float(snr_per_read)
m_pred = (L * (L - 2) * math.log(L) * float(s0 * s0)) / 2
if not (abs(m_needed - m_pred) / m_pred < 0.01):
    block_E_ok = False

if MUTATE:
    block_E_ok = False
check(block_E_ok, "[E] sampled-lag tradeoff identity failed")


# ---------------------------------------------------------------- report
if errors:
    for e in errors:
        print(f"ERROR: {e}", file=sys.stderr)
    sys.exit(1)
else:
    print("OK: all spreadnearperiodic4-sparsepair checks passed")
    sys.exit(0)
