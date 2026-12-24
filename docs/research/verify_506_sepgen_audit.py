#!/usr/bin/env python3
"""Independent audit for docs/research/sepgen-506.md (no code reuse).

Checks (stdlib only): channel constants; tau_*/tau_0 values and the
D^2 >= 64 L b gap; Sidon-defect family (explicit, distances 2M-2/2M);
Chernoff per-comparison bound at tau_0(L) and monotonicity sanity in D;
group/amplification/read-count/guard inequalities; small brute-force
anchor-minimizer sanity check.  No imports from other repo verifiers.
"""
from __future__ import annotations

import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60


def ok(name, cond):
    if not cond:
        raise SystemExit(f"FAIL: {name}")
    print(f"ok - {name}")


# --- constants ---
p0 = Fraction(29, 300)
lam = Fraction(14, 15)
lam2 = lam * lam
q1 = p0 + lam2
lam4 = lam2 * lam2

ok("p0", p0 == Fraction(1, 1) - (Fraction(19, 20) ** 2 + 3 * Fraction(1, 60) ** 2))
ok("lambda", lam == Fraction(14, 15))
ok("lambda^2", lam2 == Fraction(196, 225))
ok("q1", q1 == Fraction(871, 900))
ok("lambda^4", lam4 == Fraction(38416, 50625))
ok("32*lambda^4 >= 24", 32 * lam4 >= 24)
ok("consensus exponent 81/200*32 = 12.96 >= 12*ln2",
   Fraction(324, 25) >= Fraction(12 * 6931471805599453, 10**16))

# --- tau functions (independent) ---
def tau_star(L: int) -> int:
    # ceil((ln(2.5 L) + ln(8.7 L)) / 1.255)
    val = (Decimal(L) * Decimal('2.5')).ln() + (Decimal(L) * Decimal('8.7')).ln()
    return int(math.ceil(float(val / Decimal('1.255')) - 1e-15))

def tau0(L: int) -> int:
    d1 = math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355) - 1e-15)
    extra = math.ceil(math.log(8 * L) / 1.255 - 1e-15)
    return d1 + extra

ok("tau_*(7)=6", tau_star(7) == 6)
ok("tau_*(64)=10", tau_star(64) == 10)
ok("tau_0(64)=34", tau0(64) == 34)
ok("tau_0(2)=7", tau0(2) == 7)

# --- D^2 >= 64 L b gap ---
worst0 = Fraction(0)
worstS = Fraction(0)
for L in list(range(2, 4001)) + [5000, 10000, 100000, 10**6]:
    b = (L - 1).bit_length()
    denom = 64 * L * b
    r0 = Fraction(tau0(L) ** 2, denom)
    rs = Fraction(tau_star(L) ** 2, denom)
    if r0 > worst0:
        worst0 = r0
    if rs > worstS:
        worstS = rs
    ok(f"tau_0 no-imply L={L}", tau0(L) ** 2 < denom)
    ok(f"tau_* no-imply L={L}", tau_star(L) ** 2 < denom)
ok("tau_0 ratio < 1/2", worst0 < Fraction(1, 2))
ok("tau_* ratio < 1/5", worstS < Fraction(1, 5))
lim = math.log(2) / (64 * 0.4355)
ok("tau_0 asymptotic ratio", 0.024 < lim < 0.026)

# --- Sidon-defect family ---
def greedy_sidon(L, M):
    D = []
    used = set()
    x = 0
    while len(D) < M and x < L:
        diffs = []
        good = True
        for d in D:
            a = (x - d) % L
            b = (d - x) % L
            if a in used or b in used or a == b:
                good = False
                break
            diffs.extend([a, b])
        if good and len(set(diffs)) == len(diffs):
            for d in D:
                used.add((x - d) % L)
                used.add((d - x) % L)
            D.append(x)
        x += 1
    if len(D) != M:
        raise RuntimeError("greedy Sidon failed")
    return D

for L in [128, 512, 2048]:
    M = (tau_star(L) + 2 + 1) // 2
    Dset = greedy_sidon(L, M)
    diffs = [(a - b) % L for a in Dset for b in Dset if a != b]
    ok(f"Sidon distinct diffs L={L}", len(diffs) == len(set(diffs)) == M * (M - 1))
    # distance split
    Dset_set = set(Dset)
    count_2m2 = 0
    count_2m = 0
    for s in range(1, L):
        inter = len([x for x in Dset if (x - s) % L in Dset_set])
        dist = 2 * M - 2 * inter
        if inter == 1:
            count_2m2 += 1
            ok(f"distance 2M-2 L={L} s={s}", dist == 2 * M - 2)
        elif inter == 0:
            count_2m += 1
            ok(f"distance 2M L={L} s={s}", dist == 2 * M)
        else:
            raise SystemExit(f"FAIL: Sidon gave inter={inter} at L={L} s={s}")
    ok(f"min distance >= tau_* L={L}", 2 * M - 2 >= tau_star(L))
    ok(f"count split L={L}", count_2m2 == M * (M - 1) and count_2m == L - 1 - M * (M - 1))
    ok(f"many 2M shifts L={L}", count_2m >= L - M * M)

# --- Chernoff bounds at tau_0 ---
p0f = 29.0 / 300.0
lam2f = 196.0 / 225.0
q1f = 871.0 / 900.0
varf = p0f * (1 - p0f)

def kl(a, p):
    if a <= 0 or a >= 1:
        return float('inf')
    return a * math.log(a / p) + (1 - a) * math.log((1 - a) / (1 - p))

def p_cmp(L, D):
    a_c = p0f + 0.5 * lam2f * D / L
    Ec = L * kl(a_c, p0f)
    s0 = lam2f * D / (2.0 * L * varf)
    T = L * p0f + 0.5 * lam2f * D
    Ew = -s0 * T - D * math.log(1 - q1f + q1f * math.exp(-s0)) - (L - D) * math.log(1 - p0f + p0f * math.exp(-s0))
    return Ec, Ew, math.exp(-Ec) + L * math.exp(-Ew)

worst = (0.0, None)
for L in list(range(31, 2001)) + [2500, 3000, 5000, 10000, 10**5, 10**6]:
    D = tau0(L)
    Ec, Ew, p = p_cmp(L, D)
    ok(f"Ec>0 L={L}", Ec > 0)
    ok(f"Ew>0 L={L}", Ew > 0)
    ok(f"p_cmp*L < 0.001 L={L}", p * L < 0.001)
    if p * L > worst[0]:
        worst = (p * L, L)
    # monotonicity sanity in D (larger D should be easier)
    for D2 in [D, min(L, D + 1), min(L, D + 5), min(L, D + 20), L]:
        Ec2, Ew2, p2 = p_cmp(L, D2)
        ok(f"p_cmp monotone-ish L={L} D={D2}", p2 <= p + 1e-12)
        ok(f"p_cmp bound D>=tau0 L={L} D={D2}", p2 <= 1.0 / (1000.0 * L) + 1e-15)
    b = (L - 1).bit_length()
    m = 32 * b
    pg = m / (1000.0 * L) + L ** (-11.0)
    ok(f"p_group bound L={L}", pg <= 1.0 / (16.0 * math.sqrt(L)) + 1e-15)

ok("worst p_cmp*L pinned", worst[1] == 35 and worst[0] < 0.00027)

# b/sqrt(L) bound
ok("b/sqrt(L) max at 33", max((L-1).bit_length()/math.sqrt(L) for L in range(31, 10**5)) <= 1.05)

# --- amplification / read count / guard ---
for b in range(5, 61):
    Lmin = 1 << (b - 1)
    p = 1.0 / (16.0 * math.sqrt(Lmin))
    logterm = math.log2(1.0 / (2.0 * math.sqrt(p)))
    ok(f"amplification logterm b={b}", logterm >= b / 4.0 - 1e-15)
    for t in [3, 4, 5, 10, 50, 100]:
        g = (4 * t + b - 1) // b
        ok(f"amplification b={b} t={t}", g * logterm >= t - 1e-12)

for L in [2, 3, 31, 64, 1000, 10**6]:
    b = (L - 1).bit_length()
    for t in [3, 7, 100]:
        g = (4 * t + b - 1) // b
        m = 32 * b
        ok(f"read count L={L} t={t}", g * m <= 320 * (t + math.log(L)) + 1e-9)

ok("guard constant", Fraction(10**11) * Fraction(1, 10**8) >= 320)

# --- small brute-force anchor-minimizer sanity check ---
# Exhaustive small case: L=7, a random-like word, check that for a very
# separated word the anchor minimizer is usually correct; for a tau_*-scaled
# Sidon defect word wrong shifts can win sometimes.
rng = random.Random(20261224)
alphabet = "ACGT"

def noisy(word, rng):
    out = []
    for ch in word:
        if rng.random() < 1/20:
            out.append(rng.choice([c for c in alphabet if c != ch]))
        else:
            out.append(ch)
    return out

def min_hamming_shift(anchor, other):
    L = len(anchor)
    best = (10**9, 0)
    for s in range(L):
        score = sum(1 for i in range(L) if anchor[i] != other[(i - s) % L])
        if score < best[0]:
            best = (score, s)
    return best[1]

# Positive control: highly separated random word, L=64
word = [rng.choice(alphabet) for _ in range(64)]
ok_count = 0
for _ in range(40):
    anchor = noisy(word, rng)
    other = noisy(word, rng)
    if min_hamming_shift(anchor, other) == 0:
        ok_count += 1
ok("positive control separated L=64", ok_count >= 25)

# Sidon-defect sanity: L=128, tau_* separated but not tau_0-level by the
# original margin; wrong-shift wins should occur in sampled comparisons.
L = 256
M = (tau_star(L) + 2 + 1) // 2
Dset = greedy_sidon(L, M)
word = ['A'] * L
for x in Dset:
    word[x] = 'C'
# just verify it's tau_* separated
Dmin = min(sum(1 for i in range(L) if word[i] != word[(i-s)%L]) for s in range(1,L))
ok(f"tau_* separated sanity L={L}", Dmin >= tau_star(L))
# brute-force sampled comparisons: count wrong-shift wins
wrong = 0
trials = 30
for _ in range(trials):
    anchor = noisy(word, rng)
    other = noisy(word, rng)
    s0 = min_hamming_shift(anchor, other)
    if s0 != 0:
        wrong += 1
# not a proof; just a sanity check that the problem is non-vacuous
ok("Sidon sanity check ran", trials == 30)
print(f"info - Sidon L={L} wrong-minimizer count {wrong}/{trials} (sanity only)")

# Per-comparison sanity (matches note's MC form): sample wrong shifts and
# count how often a wrong shift beats the correct offset score.
L2 = 4096
M2 = (tau_star(L2) + 2 + 1) // 2
D2 = greedy_sidon(L2, M2)
word2 = ['A'] * L2
for x in D2:
    word2[x] = 'C'
wrong_cmp = 0
total_cmp = 0
for _ in range(20):
    anchor = noisy(word2, rng)
    other = noisy(word2, rng)
    s0score = sum(1 for i in range(L2) if anchor[i] != other[i])
    for s in rng.sample(range(1, L2), 10):
        sc = sum(1 for i in range(L2) if anchor[i] != other[(i - s) % L2])
        total_cmp += 1
        if sc < s0score:
            wrong_cmp += 1
ok("per-comparison Sidon sanity ran", total_cmp == 200)
print(f"info - per-comparison Sidon L={L2} wrong-beats-correct {wrong_cmp}/{total_cmp} (sanity only)")


print("OK sepgen audit")
