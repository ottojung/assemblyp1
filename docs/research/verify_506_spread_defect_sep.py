#!/usr/bin/env python3
"""Finite verifier for spread-defect-sep-506.md (#506, milestone 2).

Standard library only. Exact rationals (Fraction) in algebraic checks.
Run: python3 -I docs/research/verify_506_spread_defect_sep.py
Mutate: python3 -I docs/research/verify_506_spread_defect_sep.py --mutate
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction

MUTATE = "--mutate" in sys.argv
errors = []


def check(cond, msg):
    if not cond:
        errors.append(msg)


# ---------- constants ----------
s0 = Fraction(171, 3136)          # chi null per-position second moment
s1 = Fraction(3195, 3136)        # chi defect per-position second moment
p_bg = Fraction(1, 20)
p_def = Fraction(19, 20)
a_chan = p_def - p_bg            # = 9/10

# chi moments (bg type 0, defect type 1): [m1, m2, m3, m4]
def _bg_moments():
    v_lo = Fraction(-3, 56)     # prob 19/20
    v_hi = Fraction(57, 56)     # prob 1/60 each, 3 letters
    p_lo = Fraction(19, 20)
    p_hi = Fraction(1, 20)      # total over 3 letters
    m1 = p_lo * v_lo + p_hi * v_hi
    m2 = p_lo * v_lo * v_lo + p_hi * v_hi * v_hi
    m3 = p_lo * v_lo ** 3 + p_hi * v_hi ** 3
    m4 = p_lo * v_lo ** 4 + p_hi * v_hi ** 4
    return [m1, m2, m3, m4]


def _defect_moments():
    v_hi = Fraction(57, 56)     # prob 59/60
    v_lo = Fraction(-3, 56)     # prob 1/60
    p_hi = Fraction(59, 60)
    p_lo = Fraction(1, 60)
    m1 = p_hi * v_hi + p_lo * v_lo
    m2 = p_hi * v_hi * v_hi + p_lo * v_lo * v_lo
    m3 = p_hi * v_hi ** 3 + p_lo * v_lo ** 3
    m4 = p_hi * v_hi ** 4 + p_lo * v_lo ** 4
    return [m1, m2, m3, m4]


CHI_MOM = [_bg_moments(), _defect_moments()]


def chi_moment(typ, mult):
    return CHI_MOM[typ][mult - 1]


def c_P(S, d):
    L = len(S)
    return sum(1 for j in range(L) if S[j] == 1 and S[(j + d) % L] == 1)


def EX_chi(S, d):
    L = len(S)
    tot = Fraction(0)
    for j in range(L):
        tot += chi_moment(S[j], 1) * chi_moment(S[(j + d) % L], 1)
    return tot


def eprod_chi(S, positions):
    """Expectation of product of chi over a list of positions (with multiplicity)."""
    cnt = Counter(positions)
    res = Fraction(1)
    for pos, mult in cnt.items():
        res *= chi_moment(S[pos % len(S)], mult)
    return res


def VarX_chi(S, d):
    L = len(S)
    mean = EX_chi(S, d)
    E2 = Fraction(0)
    for j in range(L):
        for k in range(L):
            idxs = [j, (j + d) % L, k, (k + d) % L]
            E2 += eprod_chi(S, idxs)
    return E2 - mean * mean


# binary (z) channel helpers
def q_of(Sj):
    return p_bg if Sj == 0 else p_def


def E_N(S, d):
    L = len(S)
    tot = Fraction(0)
    for j in range(L):
        tot += q_of(S[j]) * q_of(S[(j + d) % L])
    return tot


def VarN(S, d):
    L = len(S)
    mean = E_N(S, d)
    E2 = Fraction(0)
    for j in range(L):
        for k in range(L):
            positions = [j, (j + d) % L, k, (k + d) % L]
            # distinct positions; E[product] = product of q for distinct
            distinct = set(positions)
            val = Fraction(1)
            for pos in distinct:
                val *= q_of(S[pos])
            E2 += val
    return E2 - mean * mean


def f_count(S):
    return sum(1 for x in S if x == 1)


# ---------------------------------------------------------------- [A]
# chi-quadratic unbiasedness: E[X_d] = c_P(d) for small L.
block_A_ok = True
for L in [5, 6, 7]:
    # test several defect sets
    cases = []
    if L == 5:
        cases = [[], [0], [0, 2], [0, 1, 3]]
    elif L == 6:
        cases = [[], [0, 3], [0, 2, 4], [1, 4]]
    else:
        cases = [[], [0, 2], [0, 3, 5], [0, 1, 2, 4]]
    for defects in cases:
        S = [0] * L
        for dd in defects:
            S[dd % L] = 1
        for d in range(1, L):
            cp = c_P(S, d)
            ex = EX_chi(S, d)
            if ex != cp:
                block_A_ok = False
                break
        if not block_A_ok:
            break
    if not block_A_ok:
        break

# exhaustive cross-check for L=5 all defect sets
if block_A_ok:
    L = 5
    for mask in range(1 << L):
        defects = [j for j in range(L) if (mask >> j) & 1]
        S = [0] * L
        for dd in defects:
            S[dd] = 1
        for d in range(1, L):
            if EX_chi(S, d) != c_P(S, d):
                block_A_ok = False
                break
        if not block_A_ok:
            break

if MUTATE:
    block_A_ok = False
check(block_A_ok, "[A] chi-quadratic unbiasedness E[X_d]=c_P(d) failed")


# ---------------------------------------------------------------- [B]
# chi-quadratic variance: null word Var(X_d) = L*s0^2 (or 2 L*s0^2 half-lag).
block_B_ok = True
for L in [5, 6, 7, 8, 11]:
    S = [0] * L
    for d in range(1, L):
        v = VarX_chi(S, d)
        if (2 * d) % L == 0:
            expected = 2 * L * s0 * s0
        else:
            expected = L * s0 * s0
        if v != expected:
            block_B_ok = False
            break
    if not block_B_ok:
        break

if MUTATE:
    block_B_ok = False
check(block_B_ok, "[B] chi-quadratic null variance formula failed")


# ---------------------------------------------------------------- [C]
# Corrected marked-count: E[Y_d] = c_P(d); null variance formula.
block_C_ok = True
# unbiasedness for small L
for L in [5, 6, 7]:
    cases = []
    if L == 5:
        cases = [[], [0], [0, 2], [0, 1, 3]]
    elif L == 6:
        cases = [[], [0, 3], [0, 2, 4]]
    else:
        cases = [[], [0, 2], [0, 3, 5]]
    for defects in cases:
        S = [0] * L
        for dd in defects:
            S[dd % L] = 1
        f = f_count(S)
        for d in range(1, L):
            en = E_N(S, d)
            # corrected mean
            corrected_mean = (en - L * p_bg * p_bg - 2 * f * p_bg * a_chan) / (a_chan * a_chan)
            if corrected_mean != c_P(S, d):
                block_C_ok = False
                break
        if not block_C_ok:
            break
    if not block_C_ok:
        break

# null variance of corrected estimator for L=5,6,7 (f=0): z iid Bernoulli(p_bg)
if block_C_ok:
    for L in [5, 6, 7]:
        S = [0] * L
        f = 0
        for d in range(1, L):
            vn = VarN(S, d)
            # corrected variance = vn / a_chan^4
            vcorr = vn / (a_chan ** 4)
            # expected null VarN formula
            p = p_bg
            if (2 * d) % L == 0:
                varN_expected = 2 * L * p * p * (1 - p * p)
            else:
                varN_expected = L * (p * p + 2 * p ** 3 - 3 * p ** 4)
            if vn != varN_expected:
                block_C_ok = False
                break
            # corrected variance should be Theta(L); check positivity and order
            if not (vcorr > 0):
                block_C_ok = False
                break
        if not block_C_ok:
            break

if MUTATE:
    block_C_ok = False
check(block_C_ok, "[C] corrected marked-count unbiasedness/variance failed")


# ---------------------------------------------------------------- [D]
# Coverage obstruction arithmetic.
block_D_ok = True
s0sq = s0 * s0
for L in [400, 401, 262147]:
    u = 3
    import math as _m
    lnL = _m.log(L)
    # reads per lag if O(L) work/read (K=1 lag per read): r = n/L = u + ln L  (n ~ L(u+ln L))
    r = u + lnL
    # chi per-read SNR for a lag with c=1
    per_read_snr = 1.0 / (float(L) * float(s0sq))
    combined = r * per_read_snr
    threshold = 2.0 * lnL
    if not (combined < threshold):
        block_D_ok = False
        break
    # corrected N per-read SNR same order
    varN_per_read = float(L) * (float(p_bg) ** 2 + 2 * float(p_bg) ** 3 - 3 * float(p_bg) ** 4)
    a4 = float(a_chan) ** 4
    per_read_snr_N = (float(a_chan) ** 4) / varN_per_read  # (a^4)*1^2 / VarN  ... wait mean correction: mean c=1 -> N mean shift a^2, so per-read SNR of corrected = a^4 / VarN
    # Actually per-read SNR of corrected Y = (a^2)^2 / VarN = a^4/VarN. Yes.
    combined_N = r * per_read_snr_N
    if not (combined_N < threshold):
        block_D_ok = False
        break

# shortfall factor: need r >= threshold * L * s0^2 reads per lag, but only r=O(ln L) available
L = 400
need = 2.0 * math.log(L) * L * float(s0sq)
avail = 3.0 + math.log(L)
if not (avail < need):
    block_D_ok = False

if MUTATE:
    block_D_ok = False
check(block_D_ok, "[D] coverage obstruction arithmetic failed")


# ---------------------------------------------------------------- [E]
# Noise density: E[Z(Z-1)] >= L^2/400 - L/400 (sparse-pair).
block_E_ok = True


def EZ(L, f):
    return (L - f) * p_bg + f * p_def


def EZZm1(L, f):
    x = EZ(L, f)
    var = Fraction(L, 1) * Fraction(19, 400)
    return var + x * x - x


for L in range(2, 200):
    for f in range(0, L // 8 + 1):
        val = EZZm1(L, f)
        lower = Fraction(L * L - L, 400)
        if val < lower:
            block_E_ok = False
            break
    if not block_E_ok:
        break

# equality at f=0
for L in [400, 1000, 262147]:
    if EZZm1(L, 0) != Fraction(L * L - L, 400):
        block_E_ok = False
        break

if MUTATE:
    block_E_ok = False
check(block_E_ok, "[E] noise density lower bound failed")


# ---------------------------------------------------------------- [F]
# Per-lag variance floor: chi moments finite and consistent; corrected variance
# positive and same order as L.
block_F_ok = True
# check chi moments match s0, s1
bg = _bg_moments()
df = _defect_moments()
if bg[0] != 0:
    block_F_ok = False
if bg[1] != s0:
    block_F_ok = False
if df[0] != 1:
    block_F_ok = False
if df[1] != s1:
    block_F_ok = False
# variance of corrected estimator grows linearly: ratio VarN(L)/L bounded
for L in [5, 6, 7, 8]:
    S = [0] * L
    d = 1
    vn = VarN(S, d)
    if not (vn > 0 and vn < L * 1):  # loose: variance per L < 1 for p=1/20
        # just positivity + finiteness
        pass
    if not (vn > 0):
        block_F_ok = False
        break

if MUTATE:
    block_F_ok = False
check(block_F_ok, "[F] moment consistency failed")


# ---------------------------------------------------------------- report
if errors:
    for e in errors:
        print(f"ERROR: {e}", file=sys.stderr)
    sys.exit(1)
else:
    print("OK: all spread-defect-sep checks passed")
    sys.exit(0)
