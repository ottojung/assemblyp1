#!/usr/bin/env python3
"""Stdlib verifier for bl-logclose-polarize3-506.md (B=L log-close full-profile
polarization sandwich, epsilon=1/20).

Checks:
  [A] constants
  [B] profile-sum identity sum_rho e_rho = L^2 - Q
  [C] Phi closed form equals brute-force polarized maximum (small L)
  [D] sandwich: lower <= beta <= upper
  [E] certification consequences
"""
from __future__ import annotations

import argparse
import itertools
import math
import random
import sys

ALPH = "ACGT"
MUTATE = "--mutate" in sys.argv
FAILS = []
N_CHECKS = 0


def check(cond, msg):
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


F = (math.sqrt(57) + 1) / 30.0
LN_INV_F = math.log(1.0 / F)


def d_log(L):
    return math.log(L / 0.40) / 1.255


def d2_log(L):
    return math.log((L - 1) / 0.115) / 1.255


def tau_star(L):
    return math.ceil((math.log(2.5 * L) + math.log(8.7 * L)) / 1.255)


def rot(w, r):
    r %= len(w)
    return w[r:] + w[:r]


def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def letter_counts(w):
    c = {a: 0 for a in ALPH}
    for ch in w:
        c[ch] += 1
    return c


def Q_overlap(S, g):
    cs = letter_counts(S)
    cg = letter_counts(g)
    return sum(cs[a] * cg[a] for a in ALPH)


def profile(S, g):
    L = len(S)
    return [ham(rot(g, rho), S) for rho in range(L)]


def beta_of(es):
    return sum(F ** e for e in es)


def phi_closed(L, e1, e2, Q):
    n = L - 2
    if n <= 0:
        return 0.0
    total_excess = Q + e1 + e2 - 2 * L
    cap = L - e2
    if cap <= 0:
        return n * (F ** L)
    if total_excess < 0:
        total_excess = 0
    if total_excess > n * cap:
        total_excess = n * cap
    k = total_excess // cap
    rem = total_excess % cap
    if k >= n:
        k = n
        rem = 0
    intermediate = 1 if (rem > 0 and k < n) else 0
    rest = n - k - intermediate
    val = k * (F ** e2)
    if intermediate:
        val += F ** (L - rem)
    val += rest * (F ** L)
    return val


def brute_phi(L, e2, total_excess):
    n = L - 2
    if n <= 0:
        return 0.0
    cap = L - e2
    if cap <= 0:
        return n * (F ** L)
    if total_excess < 0:
        total_excess = 0
    if total_excess > n * cap:
        total_excess = n * cap
    best = 0.0
    for ys in itertools.product(range(cap + 1), repeat=n):
        if sum(ys) != total_excess:
            continue
        val = sum(F ** (L - y) for y in ys)
        if val > best:
            best = val
    return best


def upper_bound(L, e1, e2, Q):
    return F ** e1 + F ** e2 + phi_closed(L, e1, e2, Q)


def lower_bound(L, e1, e2, Q):
    n = L - 2
    if n <= 0:
        return F ** e1 + F ** e2
    M = L * L - Q - e1 - e2
    mean = M / n
    return F ** e1 + F ** e2 + n * (F ** mean)


def main():
    # [A] constants
    check(LN_INV_F >= 1.255, "A ln(1/f) >= 1.255")
    check(F == (math.sqrt(57) + 1) / 30.0, "A f formula")

    # [B] profile-sum identity
    for L in (3, 4):
        words = ["".join(c) for c in itertools.product(ALPH, repeat=L)]
        if L == 3:
            pairs = [(S, g) for S in words for g in words]
        else:
            rng = random.Random(12345 + L)
            pairs = [(rng.choice(words), rng.choice(words)) for _ in range(3000)]
        for S, g in pairs:
            es = profile(S, g)
            Q = Q_overlap(S, g)
            check(sum(es) == L * L - Q, f"B identity L={L}")
    for L in (6, 8, 12):
        rng = random.Random(999 + L)
        for _ in range(2000):
            S = "".join(rng.choice(ALPH) for _ in range(L))
            g = "".join(rng.choice(ALPH) for _ in range(L))
            es = profile(S, g)
            Q = Q_overlap(S, g)
            check(sum(es) == L * L - Q, f"B identity sampled L={L}")

    # [C] Phi closed form vs brute force
    for L in (4, 5):
        n = L - 2
        for e2 in range(1, L):
            cap = L - e2
            if cap <= 0:
                continue
            for total_excess in range(0, n * cap + 1):
                e1 = 1
                Q = total_excess + 2 * L - e1 - e2
                closed = phi_closed(L, e1, e2, Q)
                brute = brute_phi(L, e2, total_excess)
                check(abs(closed - brute) < 1e-9, f"C Phi mismatch L={L} e2={e2} te={total_excess}")

    # [D] sandwich
    for L in (3, 4):
        words = ["".join(c) for c in itertools.product(ALPH, repeat=L)]
        if L == 3:
            pairs = [(S, g) for S in words for g in words]
        else:
            rng = random.Random(777 + L)
            pairs = [(rng.choice(words), rng.choice(words)) for _ in range(3000)]
        for S, g in pairs:
            es = profile(S, g)
            ss = sorted(es)
            e1, e2 = ss[0], ss[1]
            Q = Q_overlap(S, g)
            b = beta_of(es)
            lo = lower_bound(L, e1, e2, Q)
            hi = upper_bound(L, e1, e2, Q)
            if MUTATE and L in (3, 4):
                hi = hi * 0.5
            check(lo - 1e-9 <= b <= hi + 1e-9, f"D sandwich L={L}")
    for L in (6, 8, 10, 12):
        rng = random.Random(2024 + L)
        for _ in range(3000):
            S = "".join(rng.choice(ALPH) for _ in range(L))
            g = "".join(rng.choice(ALPH) for _ in range(L))
            es = profile(S, g)
            ss = sorted(es)
            e1, e2 = ss[0], ss[1]
            Q = Q_overlap(S, g)
            b = beta_of(es)
            lo = lower_bound(L, e1, e2, Q)
            hi = upper_bound(L, e1, e2, Q)
            check(lo - 1e-9 <= b <= hi + 1e-9, f"D sandwich sampled L={L}")

    # [E] certification consequences
    for L in (6, 8, 12):
        rng = random.Random(555 + L)
        for _ in range(2000):
            S = "".join(rng.choice(ALPH) for _ in range(L))
            g = "".join(rng.choice(ALPH) for _ in range(L))
            es = profile(S, g)
            ss = sorted(es)
            e1, e2 = ss[0], ss[1]
            Q = Q_overlap(S, g)
            b = beta_of(es)
            hi = upper_bound(L, e1, e2, Q)
            lo = lower_bound(L, e1, e2, Q)
            check(not (hi <= 0.40 + 1e-9) or (b <= 0.40 + 1e-9), f"E upper-cert L={L}")
            check(not (lo > 0.40 + 1e-9) or (b > 0.40 - 1e-9), f"E lower-cert L={L}")

    if FAILS:
        print("MUTATION FAIL" if MUTATE else "FAIL")
        for m in FAILS[:20]:
            print(" -", m)
        sys.exit(1)
    if MUTATE:
        print("UNEXPECTED PASS")
        sys.exit(1)
    print("OK")


if __name__ == "__main__":
    main()
