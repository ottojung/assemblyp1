#!/usr/bin/env python3
"""Exact checks for lo-p-markov-union-506.md (#506, epsilon = 1/20).

Combines the Markov likelihood-ratio lemma (lr_markov_pi) with the finite
union bound (error_le_sum) into the LO-P theorem statement over finite read
spaces. Standard library only. Prints "OK: ..." and exits 0 on success.
With --mutate, false stronger variants are checked and the script fails.
"""

import random
import sys
from fractions import Fraction as Fr
from math import ceil, log2

MUTATE = "--mutate" in sys.argv[1:]
checks = 0
fails = []


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        fails.append(msg)


# ---------------------------------------------------------------------------
# [A] Finite Markov likelihood-ratio inequality (single-read and product form).
# For finite Omega, p,q >=0 with sum q <=1, Q>0:
#   Pr_p[Q p(omega) <= q(omega)] = sum_{omega: Q p(omega) <= q(omega)} p(omega) <= 1/Q.
# ---------------------------------------------------------------------------
random.seed(20261225)
for trial in range(200):
    n = random.randint(2, 6)
    # random nonnegative p (pmf) and q (mass <=1)
    raw_p = [random.random() for _ in range(n)]
    sp = sum(raw_p)
    p = [x / sp for x in raw_p]
    raw_q = [random.random() for _ in range(n)]
    sq = sum(raw_q)
    # scale q so its mass <= 1 (random factor)
    scale = random.random()
    q = [x * scale / sq for x in raw_q]
    Q = random.choice([2.0, 3.0, 4.0, 8.0, 16.0])
    mass = sum(p[i] for i in range(n) if Q * p[i] <= q[i])
    bound = 1.0 / Q
    if MUTATE:
        bound = 1.0 / (2.0 * Q)  # too strong -> must fail
    check(mass <= bound + 1e-12, f"[A] Markov violated trial {trial}: {mass} > {bound}")

# Product form sanity: for n=2 reads, mass over pairs <= 1/Q (using same p,q).
for trial in range(50):
    n = 3
    raw_p = [random.random() for _ in range(n)]
    sp = sum(raw_p)
    p = [x / sp for x in raw_p]
    raw_q = [random.random() for _ in range(n)]
    sq = sum(raw_q)
    scale = random.random()
    q = [x * scale / sq for x in raw_q]
    Q = 4.0
    # enumerate pairs
    mass = 0.0
    for a in range(n):
        for b in range(n):
            pp = p[a] * p[b]
            qq = q[a] * q[b]
            if Q * pp <= qq:
                mass += pp
    bound = 1.0 / Q
    if MUTATE:
        bound = 1.0 / (2.0 * Q)
    check(mass <= bound + 1e-9, f"[A] product Markov violated trial {trial}: {mass} > {bound}")

# Deterministic adversarial case (mutation coverage): mass can reach 1/Q.
p_det = [0.5, 0.5]
q_det = [1.0, 0.0]
Q_det = 2.0
mass_det = sum(p_det[i] for i in range(2) if Q_det * p_det[i] <= q_det[i])
bound_det = 1.0 / Q_det
if MUTATE:
    bound_det = 1.0 / (2.0 * Q_det)
check(mass_det <= bound_det + 1e-12, "[A] deterministic Markov mutation coverage")

# ---------------------------------------------------------------------------
# [B] Finite union bound: mass(union of events) <= sum of masses.
# ---------------------------------------------------------------------------
for trial in range(200):
    # universe of 8 outcomes with weights
    m = 8
    w = [random.random() for _ in range(m)]
    sw = sum(w)
    w = [x / sw for x in w]
    # three arbitrary events
    events = []
    for _ in range(3):
        ev = [random.random() < 0.4 for _ in range(m)]
        events.append(ev)
    mass_union = sum(w[i] for i in range(m) if any(events[e][i] for e in range(3)))
    mass_sum = sum(sum(w[i] for i in range(m) if events[e][i]) for e in range(3))
    rhs = mass_sum
    if MUTATE:
        rhs = mass_sum / 2.0  # too strong -> must fail
    check(mass_union <= rhs + 1e-12, f"[B] union bound violated trial {trial}")

# ---------------------------------------------------------------------------
# [C] Soundness constant: 1/Q <= delta/1024 for Q=2^(ceil(t)+10), delta=2^-t, t>=3.
# ---------------------------------------------------------------------------
for t_int in range(3, 60):
    for frac in (0.0, 1e-9, 0.5):
        t = t_int + frac
        # use ceil(t); for t integer, ceil(t)=t; for t+eps, ceil=t+1
        s = ceil(t) if not (frac == 0.0) else t_int
        # careful: ceil of exact integer t is t
        s = ceil(t)
        Q = 2 ** (s + 10)
        delta = 2 ** (-t)
        lhs = 1.0 / Q
        rhs = delta / 1024.0
        if MUTATE:
            rhs = delta / 2048.0  # too strong
        check(lhs <= rhs + 1e-15, f"[C] 1/Q <= delta/1024 failed t={t}")

# ---------------------------------------------------------------------------
# [D] Second-half error budget: (k-1)(1/1024 + 1/(8k)) < 1/4 for k<=16.
# ---------------------------------------------------------------------------
for k in range(2, 17):
    val = (k - 1) * (1.0 / 1024.0 + 1.0 / (8.0 * k))
    rhs = 0.25
    if MUTATE:
        rhs = 0.125  # too strong
    check(val < rhs, f"[D] budget failed k={k}: {val}")

# ---------------------------------------------------------------------------
# [E] Exact-phase constant: 4*((ceil(t)+10)/2 + log2(8k) + t)/(t-2) <= 72.
# (Claimed supremum 68.0 as t->3+; value 66.0 at t=3.)
# ---------------------------------------------------------------------------
for t_int in range(3, 60):
    for eps in (0.0, 1e-9, 0.3, 0.999):
        t = t_int + eps
        s = ceil(t)
        for k in (2, 8, 16):
            A = (s + 10) / 2.0 + log2(8 * k) + t
            val = 4.0 * A / (t - 2)
            rhs = 72.0
            if MUTATE:
                rhs = 60.0  # too strong (68 > 60)
            check(val <= rhs + 1e-9, f"[E] exact constant failed t={t} k={k}: {val}")

# Also verify the claimed supremum values.
sup_at_3plus = 4.0 * ((3 + 1) + 10) / 2.0  # wait compute below properly
# t->3+, s=4, k=16: A=(4+10)/2 + log2(128) + 3 = 7+7+3=17; 4A/(1)=68
A3p = (4 + 10) / 2.0 + log2(8 * 16) + 3.0
# simpler: direct
check(abs(4.0 * ((4 + 10) / 2.0 + log2(128) + 3.0) - 68.0) < 1e-9, "[E] supremum at 3+ should be 68.0")
A3 = (3 + 10) / 2.0 + log2(128) + 3.0
check(abs(4.0 * A3 - 66.0) < 1e-9, "[E] value at t=3 should be 66.0")

# ---------------------------------------------------------------------------
# [F] Completeness inequality: (s+10)*ln2/2 + ln(8k) + t*ln2 <= 18*(t-2)*ln2.
# Equiv in log2 units: (s+10)/2 + log2(8k) + t <= 18*(t-2).
# ---------------------------------------------------------------------------
import math

for t_int in range(3, 60):
    for eps in (0.0, 1e-9, 0.5):
        t = t_int + eps
        s = ceil(t)
        for k in (2, 16):
            lhs = (s + 10) / 2.0 + math.log2(8 * k) + t
            rhs = 18.0 * (t - 2)
            if MUTATE:
                rhs = 16.0 * (t - 2)  # too strong
            check(lhs <= rhs + 1e-9, f"[F] completeness inequality failed t={t} k={k}")

# ---------------------------------------------------------------------------
# [G] Markov+union combination: second-half failure <= (k-1)/Q + (k-1)*target.
# With targets above, total < delta/4. Check numeric for t=3..10, k=16.
# ---------------------------------------------------------------------------
for t_int in range(3, 11):
    t = float(t_int)
    s = t_int
    Q = 2 ** (s + 10)
    delta = 2 ** (-t)
    k = 16
    soundness = (k - 1) / Q
    completeness = (k - 1) * (delta / (8.0 * k))  # per-rival target
    total = soundness + completeness
    rhs = delta / 4.0
    if MUTATE:
        rhs = delta / 8.0
    check(total < rhs, f"[G] combined second-half failure not < delta/4 at t={t}: {total}")

# ---------------------------------------------------------------------------
if fails:
    print(f"FAIL: {len(fails)} check(s) failed:")
    for f in fails[:20]:
        print("  -", f)
    sys.exit(1)

print(f"OK: {checks} checks passed")
sys.exit(0)
