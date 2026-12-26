#!/usr/bin/env python3
"""Verifier for docs/research/periodicrunh-506.md (Prony/Fourier partial step).

Standard library only. Prints OK lines and exits 0 on success.
With --mutate, flips one checked claim and exits nonzero.
"""
from __future__ import annotations

import argparse
import cmath
import math
import random

S0 = 171 / 3136


def check_identity(errors):
    random.seed(12345)
    for trial in range(20):
        L = random.choice([5, 7, 9, 11])
        x = [random.uniform(-1.0, 1.0) for _ in range(L)]
        omega = cmath.exp(2j * math.pi / L)
        X = [0.0 + 0.0j] * L
        for d in range(L):
            s = 0.0 + 0.0j
            for j in range(L):
                s += x[j] * x[(j + d) % L]
            X[d] = s
        for r in range(L):
            lhs = sum(X[d] * (omega ** (r * d)) for d in range(L))
            Ar = sum(x[j] * (omega ** (r * j)) for j in range(L))
            rhs = abs(Ar) ** 2
            if abs(lhs.imag) > 1e-9 or abs(lhs.real - rhs) > 1e-9:
                errors.append("FI identity failed L=%d r=%d" % (L, r))
                return


def check_prony(errors):
    L = 7
    c = [0.0] * L
    c[2] = 1.0
    c[5] = 2.0
    k = 2
    omega = cmath.exp(2j * math.pi / L)
    samples = []
    for r in range(2 * k):
        S = sum(c[d] * (omega ** (r * d)) for d in range(L))
        samples.append(S)
    found = None
    for a in range(L):
        for b in range(a + 1, L):
            M00 = omega ** (0 * a)
            M01 = omega ** (0 * b)
            M10 = omega ** (1 * a)
            M11 = omega ** (1 * b)
            det = M00 * M11 - M01 * M10
            v0 = (samples[0] * M11 - M01 * samples[1]) / det
            v1 = (M00 * samples[1] - samples[0] * M10) / det
            ok = True
            for r in range(2 * k):
                val = v0 * (omega ** (r * a)) + v1 * (omega ** (r * b))
                if abs(val - samples[r]) > 1e-9:
                    ok = False
                    break
            if ok:
                found = (a, b)
                break
        if found:
            break
    if found != (2, 5):
        errors.append("Prony recovery failed: found %s" % (found,))


def check_obstruction_arithmetic(errors):
    for L in [400, 401, 262147]:
        f = L // 8
        k = f * (f - 1)
        if not (2 * k > L):
            errors.append("obstruction arithmetic failed: 2k<=L for L=%d" % L)
    for L in [400, 401]:
        f = 2
        k = f * (f - 1)
        if not (2 * k < L):
            errors.append("bounded case failed: 2k>=L for L=%d" % L)


def check_constants(errors):
    s0 = S0
    two_over = 2.0 / (s0 * s0)
    one_over = 1.0 / (s0 * s0)
    if abs(two_over - 672.651) > 1.0:
        errors.append("2/s0^2 mismatch: %s" % two_over)
    if abs(one_over - 336.325) > 1.0:
        errors.append("1/s0^2 mismatch: %s" % one_over)


def check_coverage(errors):
    import math
    u = 3
    for L in [400, 401, 262147]:
        lhs = u + math.log(L)
        rhs = 4 * L * S0 * S0 * math.log(L)
        if not (lhs < rhs):
            errors.append("coverage inequality failed L=%d" % L)
    missed = math.exp(-u)
    if abs(missed - 0.049787) > 1e-4:
        errors.append("missed lags mismatch: %s" % missed)
    cov = math.exp(-missed)
    if abs(cov - 0.95143) > 1e-4:
        errors.append("coverage prob mismatch: %s" % cov)


def check_adaptivity(errors):
    for L in [400, 401, 262147]:
        K_min = 4 * S0 * S0 * L
        if not (K_min > 1):
            errors.append("adaptivity K_min not >1 for L=%d" % L)


def main():
    global S0
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()

    if args.mutate:
        S0 = 170 / 3136
        mutated = True
    else:
        mutated = False

    errors = []
    check_identity(errors)
    check_prony(errors)
    check_obstruction_arithmetic(errors)
    check_constants(errors)
    check_coverage(errors)
    check_adaptivity(errors)

    if mutated:
        if not errors:
            print("MUTATION NOT DETECTED")
            return 1
        print("MUTATION DETECTED (expected failure)")
        return 1

    if errors:
        for e in errors:
            print("FAIL: %s" % e)
        return 1
    print("OK: periodicrunh (Prony/Fourier partial step + adaptivity obstruction) verified")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
EOF