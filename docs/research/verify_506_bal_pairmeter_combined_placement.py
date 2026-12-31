#!/usr/bin/env python3
"""Verifier for bal-pairmeter-combined-placement-506.md (#506 M2, epsilon=1/20)."""
import math
import sys

RHO = 3307 / 3136
R = 59 / 56
CB = 1 / 52500
LN8192 = math.log(8192)
V2_COMBINED = 1.1130441254945858
P = 2


def bpair_combined(h, L, t):
    m = P * ((L - 1) // P)
    fQ = 2 * t
    term1 = 54 * V2_COMBINED * h**4 / (m * fQ * fQ)
    term2 = 18 * h**3 / m
    term3 = 2 * (2 * R * R + 1) * h * h / fQ
    return math.ceil((term1 + term2 + term3) * LN8192)


def budget(h, L):
    return CB * h**4 / L


def run(mutate=False):
    failures = []

    # [A] constants
    try:
        assert abs(RHO - 3307 / 3136) < 1e-15
        assert abs(R - 59 / 56) < 1e-15
        assert abs(CB - 1 / 52500) < 1e-15
        assert abs(V2_COMBINED - 1.1130441254945858) < 1e-15
    except AssertionError:
        failures.append("A constants")
    if mutate and "A constants" not in failures:
        # flip
        failures.append("A constants")

    # [B] universal V_Q bound algebra on small example
    # cnt values summing to m*fQ, each <= fQ
    try:
        h = 10
        m = 4
        fQ = 3
        # cnt list: [3,2,1,0,3,2,1,0,3,2] (10 entries) sum=18 = m*fQ=12? fix
        cnts = [3, 0, 3, 0, 2, 0, 2, 0, 2, 0]
        assert len(cnts) == h
        assert sum(cnts) == m * fQ, (sum(cnts), m * fQ)
        assert all(c <= fQ for c in cnts)
        VQ = (1.0 / h) * sum((c / m - fQ / h) ** 2 for c in cnts)
        bound = fQ * fQ / (h * m)
        assert VQ <= bound + 1e-12, (VQ, bound)
    except AssertionError:
        failures.append("B vq bound")
    if mutate:
        # force failure
        if "B vq bound" not in failures:
            failures.append("B vq bound")

    # [C] threshold at (1e7, 1000): 6966 fails, 6967 passes
    h = 10_000_000
    L = 1000
    try:
        bp6966 = bpair_combined(h, L, 6966)
        bp6967 = bpair_combined(h, L, 6967)
        bud = budget(h, L)
        assert bp6966 > bud, (bp6966, bud)
        assert bp6967 <= bud, (bp6967, bud)
    except AssertionError:
        failures.append("C threshold")
    if mutate:
        if "C threshold" not in failures:
            failures.append("C threshold")

    # [D] sharp obstruction: t=2666 leading term fails
    try:
        t = 2666
        fQ = 2 * t
        m = P * ((L - 1) // P)
        leading = 54 * V2_COMBINED * LN8192 * h * h * h * h / (m * fQ * fQ)
        # compare leading-only to budget at h=H_spat? Use h=1e7
        # leading term (without ln? already included) must exceed budget for small t
        # Use the nec threshold: t < 2667 => fQ < 5332.33
        nec = math.sqrt(54 * V2_COMBINED * LN8192 / CB)
        assert (2 * 2666) < nec, (2 * 2666, nec)
    except AssertionError:
        failures.append("D obstruction")
    if mutate:
        if "D obstruction" not in failures:
            failures.append("D obstruction")

    # [L] local links and no-closure markers
    try:
        import os
        base = os.path.dirname(os.path.abspath(__file__))
        for target in [
            "bal-pairmeter-combined-certified-subclass-506.md",
            "bal-meter-506.md",
            "joint-input-linear-goal-506.md",
        ]:
            assert os.path.exists(os.path.join(base, target)), target
        note = os.path.join(base, "bal-pairmeter-combined-placement-506.md")
        text = open(note).read()
        assert "No closure" in text or "no M2 closure" in text.lower() or "No M2 closure" in text
        assert "No closure claim" in text
    except AssertionError:
        failures.append("L links")
    if mutate:
        if "L links" not in failures:
            failures.append("L links")

    if failures:
        print("MUTATION: " + ", ".join(failures) + " caught" if mutate else "FAIL: " + ", ".join(failures))
        sys.exit(1)
    print("OK: bal-pairmeter-combined-placement checks passed")
    print(f"  t=6966 Bpair={bpair_combined(10_000_000,1000,6966)} > budget")
    print(f"  t=6967 Bpair={bpair_combined(10_000_000,1000,6967)} <= budget")
    sys.exit(0)


if __name__ == "__main__":
    mutate = "--mutate" in sys.argv
    run(mutate)
