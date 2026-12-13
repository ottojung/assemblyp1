#!/usr/bin/env python3
"""Finite exact checks for the phase-reconstruction Lean packet (#506, packet 6).

Supplements, and does not replace, the Lean proofs in
AssemblyP1/Noisy5BLCharacter.lean.  Checks (exact integer arithmetic except
where labelled numeric):

  1. unit-sum lemma instances: for 2 <= d <= 60 every residue mod d is a sum
     of at most three units (residues coprime to d);
  2. the identity gcd(lcm(a,b),e) = lcm(gcd(a,e),gcd(b,e)) for a,b,e <= 60;
  3. generalized CRT: the incremental two-modulus solver finds, for divisor
     systems t_d = R mod d (d | L, L <= 120, several R), a solution congruent
     to R modulo lcm of the moduli;
  4. (labelled numeric) per-order phase exponent for rotations: for binary
     words of length L <= 8 and each rotation, on every supported order d the
     phase ratio at the generator genOf L d is zeta_d^k (rotation by k), i.e.
     the per-order exponent satisfies s_d = k (mod d).
"""

import cmath
import math
from math import gcd

failures = []
checks = 0


def check(ok, label):
    global checks
    checks += 1
    if not ok:
        failures.append(label)


def egcd(a, b):
    if b == 0:
        return (a, 1, 0)
    g, x1, y1 = egcd(b, a % b)
    return (g, y1, x1 - (a // b) * y1)


def lcm(a, b):
    return a * b // gcd(a, b)


# 1. unit-sum lemma instances
for d in range(2, 61):
    units = [u for u in range(d) if gcd(u, d) == 1]
    pairs = set()
    for u in units:
        for v in units:
            pairs.add((u + v) % d)
    triples = set()
    for p in pairs:
        for u in units:
            triples.add((p + u) % d)
    for xi in range(d):
        check(xi in pairs or xi in triples, f"unit-sum d={d} xi={xi}")

# 2. gcd-lcm identity
for a in range(1, 61):
    for b in range(1, 61):
        lab = lcm(a, b)
        for e in range(1, 61):
            check(gcd(lab, e) == lcm(gcd(a, e), gcd(b, e)),
                  f"gcd-lcm a={a} b={b} e={e}")

# 3. generalized CRT on divisor systems from a true solution R


def solve_system(mods, res):
    # incremental: maintain x = R0 (mod M); merge each new congruence.
    R0, M = 0, 1
    for m, t in zip(mods, res):
        # find k with R0 + M*k = t (mod m): M*k = t - R0 (mod m)
        g = gcd(M, m)
        if (t - R0) % g != 0:
            return None
        _, inv, _ = egcd(M // g, m // g)
        k = ((t - R0) // g * inv) % (m // g)
        R0 = R0 + M * k
        M = lcm(M, m)
        R0 %= M
    return R0, M


for L in range(2, 121):
    divisors = [d for d in range(2, L + 1) if L % d == 0]
    if not divisors:
        continue
    Lcm = 1
    for d in divisors:
        Lcm = lcm(Lcm, d)
    for R in (0, 1, L - 1, 7 % L, 12345 % L):
        res = [R % d for d in divisors]
        sol = solve_system(divisors, res)
        check(sol is not None, f"crt solvable L={L} R={R}")
        if sol is not None:
            R0, M = sol
            check(M == Lcm, f"crt modulus L={L}")
            check(all(R0 % d == R % d for d in divisors),
                  f"crt solution L={L} R={R}")
            check((R0 - R) % Lcm == 0, f"crt agrees with R L={L} R={R}")

# 4. (labelled numeric) per-order exponent for rotations
for L in range(2, 9):
    omega = cmath.exp(2j * math.pi / L)
    gvals = [1, 4]  # two DNA letters (A, T) under g = val+1
    for mask in range(1 << L):
        w = [gvals[(mask >> i) & 1] for i in range(L)]

        def four(word, a):
            return sum(word[x] * omega ** (a * x) for x in range(L))

        for k in range(L):
            wp = [w[(x - k) % L] for x in range(L)]
            for d in range(2, L + 1):
                if L % d != 0:
                    continue
                e = L // d
                Fe = four(w, e)
                if abs(Fe) < 1e-9:
                    continue
                Fpe = four(wp, e)
                ratio = Fpe / Fe
                zeta = omega ** e
                check(abs(ratio - zeta ** k) < 1e-7,
                      f"per-order exponent L={L} k={k} d={d}")

if failures:
    print(f"FAILED: {len(failures)} of {checks} checks failed")
    for f in failures[:20]:
        print(" ", f)
    raise SystemExit(1)
print(f"OK: {checks} checks passed")
