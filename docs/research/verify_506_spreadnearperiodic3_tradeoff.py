#!/usr/bin/env python3
"""Finite verifier for spreadnearperiodic3-tradeoff-506.md.

Standard library only. Exact rationals (Fraction) in the algebraic checks;
floating point only for reported logarithms and Fano brackets. No randomness.
Run: python3 -I docs/research/verify_506_spreadnearperiodic3_tradeoff.py
Mutate: python3 -I docs/research/verify_506_spreadnearperiodic3_tradeoff.py --mutate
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


A = Fraction(57, 56)
B = Fraction(-3, 56)
s0 = Fraction(171, 3136)
s0sq = s0 * s0


def chi_of_bit(bit):
    return A if bit else B


def Ncount(L):
    def N(d):
        return Fraction(L, 2) if (L % 2 == 0 and d == L // 2) else Fraction(L)
    return N


def Q_of_z(z, w, L):
    # w is a dict/function on D_all = 1..L//2, symmetric
    chi = [chi_of_bit(b) for b in z]
    total = Fraction(0)
    for j in range(L):
        for dd in range(1, L):
            d = dd if dd <= L - dd else L - dd
            total += w[d] * chi[j] * chi[(j + dd) % L]
    return total / 2


def Q_num(z, wfun, L):
    chi = [A if b else B for b in z]
    total = Fraction(0)
    for j in range(L):
        for dd in range(1, L):
            d = dd if dd <= L - dd else L - dd
            total += wfun[d] * chi[j] * chi[(j + dd) % L]
    return total / 2


def mat_inv(M):
    n = len(M)
    aug = [list(M[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        aug[col] = [x / p for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [aug[r][c] - factor * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


# ---------------------------------------------------------------- [A]
# Exact chi moments and Lemma KB-1 by enumeration of all 2^L marked patterns.
block_A_ok = True
# moments
check(s0 == A * A / 20 + 19 * B * B / 20, "[A] s0 moment identity failed")
defect_mark_prob = Fraction(59, 60)
check(defect_mark_prob == 1 - Fraction(1, 60), "[A] defect mark probability failed")
mean_defect = defect_mark_prob * A + (1 - defect_mark_prob) * B
check(mean_defect == 1, "[A] defect mean chi != 1")

for L in (5, 6, 7):
    D = list(range(1, L // 2 + 1))
    N = Ncount(L)
    w1 = {d: Fraction((d % 3) + 1, 2) for d in D}
    w2 = {d: Fraction(1, 1) for d in D}
    p_mark = Fraction(1, 20)
    p_bg = Fraction(19, 20)
    mean1 = Fraction(0)
    mean2 = Fraction(0)
    second11 = Fraction(0)
    second12 = Fraction(0)
    total_prob = Fraction(0)
    for mask in range(1 << L):
        z = [(mask >> j) & 1 for j in range(L)]
        prob = Fraction(1)
        for b in z:
            prob *= p_mark if b else p_bg
        total_prob += prob
        q1 = Q_num(z, w1, L)
        q2 = Q_num(z, w2, L)
        mean1 += prob * q1
        mean2 += prob * q2
        second11 += prob * q1 * q1
        second12 += prob * q1 * q2
    if total_prob != 1 or mean1 != 0 or mean2 != 0:
        block_A_ok = False
    expected_var1 = s0sq * sum(N(d) * w1[d] * w1[d] for d in D)
    expected_cov12 = s0sq * sum(N(d) * w1[d] * w2[d] for d in D)
    if second11 != expected_var1 or second12 != expected_cov12:
        block_A_ok = False
    # mean under two-defect genomes
    mhyp = (L - 1) // 2
    for d0 in range(1, mhyp + 1):
        mean_h = Fraction(0)
        probsum = Fraction(0)
        for mask in range(1 << L):
            z = [(mask >> j) & 1 for j in range(L)]
            prob = Fraction(1)
            for j, b in enumerate(z):
                if j == 0 or j == d0:
                    p1 = defect_mark_prob
                else:
                    p1 = p_mark
                prob *= p1 if b else (1 - p1)
            probsum += prob
            mean_h += prob * Q_num(z, w1, L)
        if probsum != 1 or mean_h != w1[d0]:
            block_A_ok = False

if MUTATE:
    block_A_ok = False
check(block_A_ok, "[A] exact moments / Lemma KB-1 check failed")

# ---------------------------------------------------------------- [B]
# Lemmas KB-2 and KB-3 arithmetic.
block_B_ok = True
for L in (5, 6, 7, 8, 9, 10):
    D_all = list(range(1, L // 2 + 1))
    m = (L - 1) // 2
    N = Ncount(L)
    maxq = min(3, m)
    for q in range(1, maxq + 1):
        # rows w_k(d) = d^k, k = 0..q-1 (Vandermonde, full row rank)
        Arow = [[Fraction(d ** k) for d in D_all] for k in range(q)]
        C = [[Fraction(0) for _ in range(q)] for _ in range(q)]
        for i in range(q):
            for j in range(q):
                C[i][j] = s0sq * sum(
                    N(D_all[t]) * Arow[i][t] * Arow[j][t] for t in range(len(D_all))
                )
        Cinv = mat_inv(C)
        if Cinv is None:
            block_B_ok = False
            continue
        total = Fraction(0)
        for di in range(m):  # D_hyp = first m entries of D_all
            mu = [Arow[i][di] for i in range(q)]
            val = Fraction(0)
            for i in range(q):
                for j in range(q):
                    val += mu[i] * Cinv[i][j] * mu[j]
            total += val
        bound = Fraction(2 * q, 1) / (s0sq * L)
        if total > bound:
            block_B_ok = False
        if L % 2 == 1:
            sharp = Fraction(q, 1) / (s0sq * L)
            if total != sharp:
                block_B_ok = False

def h2(p):
    return -p * math.log(p) - (1 - p) * math.log(1 - p)

for L in (64, 400, 4096, 262147):
    m = (L - 1) // 2
    pe = 1.0 / L
    bracket = (1 - pe) * math.log(m) - h2(pe)
    if not (bracket >= 0.5 * math.log(L)):
        block_B_ok = False
    if not (m > 0):
        block_B_ok = False

# constant s0^2/2 report bound
half_s0sq = s0sq / 2
if not (Fraction(1486, 1000000) < half_s0sq < Fraction(1487, 1000000)):
    block_B_ok = False

if MUTATE:
    block_B_ok = False
check(block_B_ok, "[B] Lemma KB-2/KB-3 check failed")

# ---------------------------------------------------------------- [C]
# Folding identities, collisions, variance inflation, prime nondivisibility.
block_C_ok = True

def divisors(L):
    return [q for q in range(1, L + 1) if L % q == 0]

# FOLD-1 exhaustive for small L
for L in list(range(4, 11)) + [12]:
    for mask in range(1 << L):
        z = [(mask >> j) & 1 for j in range(L)]
        N = [sum(z[j] * z[(j + d) % L] for j in range(L)) for d in range(L)]
        for q in divisors(L):
            K = L // q
            u = [sum(z[j] for j in range(r, L, q)) for r in range(q)]
            for r in range(q):
                lhs = sum(u[s] * u[(s + r) % q] for s in range(q))
                rhs = sum(N[r + a * q] for a in range(K))
                if lhs != rhs:
                    block_C_ok = False
                    break
            if not block_C_ok:
                break
        if not block_C_ok:
            break
    if not block_C_ok:
        break

# Collision witness L=8, q=2: P={0,1} vs P={0,3}
def full_N_of_set(P, L):
    z = [1 if j in P else 0 for j in range(L)]
    return [sum(z[j] * z[(j + d) % L] for j in range(L)) for d in range(L)]

def fold_of_set(P, L, q):
    return [sum(1 for j in P if j % q == r) for r in range(q)]

L = 8
q = 2
u1 = fold_of_set({0, 1}, L, q)
u2 = fold_of_set({0, 3}, L, q)
N1 = full_N_of_set({0, 1}, L)
N2 = full_N_of_set({0, 3}, L)
if u1 != u2 or N1 == N2:
    block_C_ok = False
# also L=6 witness
if fold_of_set({0, 1}, 6, 2) != fold_of_set({0, 3}, 6, 2):
    block_C_ok = False
if full_N_of_set({0, 1}, 6) == full_N_of_set({0, 3}, 6):
    block_C_ok = False

# FOLD-3 variance inflation ratio checks (match stated W_r / N(d0) denominator)
for L in (8, 9, 10, 12, 15, 16):
    D_all = list(range(1, L // 2 + 1))
    N = Ncount(L)
    for q in divisors(L):
        if q == L:
            continue
        K = L // q
        classes = {}
        for d in D_all:
            r = d % q
            key = min(r, (q - r) % q)
            classes.setdefault(key, []).append(d)
        for key, ds in classes.items():
            W = sum(N(d) for d in ds)
            # stated denominator: N(d0) for each d0 in the class (and min/max over class)
            ratios = [W / N(d0) for d0 in ds]
            if not (Fraction(K - 1, 2) <= min(ratios) <= max(ratios) <= K):
                block_C_ok = False

# FOLD-4 primes only trivial divisors
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 97, 262147]:
    if not is_prime(p):
        block_C_ok = False
        continue
    if divisors(p) != [1, p]:
        block_C_ok = False

if MUTATE:
    block_C_ok = False
check(block_C_ok, "[C] folding check failed")

# ---------------------------------------------------------------- report
if errors:
    for e in errors:
        print(f"ERROR: {e}", file=sys.stderr)
    sys.exit(1)
else:
    print("OK: all spreadnearperiodic3 tradeoff checks passed")
    sys.exit(0)
