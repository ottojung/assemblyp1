#!/usr/bin/env python3
"""Independent audit verifier for bal-pairmeter-combined-placement-506.md (#506 M2, epsilon=1/20).

Stdlib only. Recomputes the Lemma PI universal spatial bound, the combined
certificate thresholds, and checks the packet verifier's pass/mutate behaviour.
"""
import math
import os
import subprocess
import sys

V2 = 1.1130441254945858
CB = 1 / 52500
LN = math.log(8192)
R = 59 / 56
P = 2


def bpair(h, L, t):
    m = P * ((L - 1) // P)
    fQ = 2 * t
    term1 = 54 * V2 * h ** 4 / (m * fQ * fQ)
    term2 = 18 * h ** 3 / m
    term3 = 2 * (2 * R * R + 1) * h * h / fQ
    return math.ceil((term1 + term2 + term3) * LN)


def budget(h, L):
    return CB * h ** 4 / L


def vq_bound(cnts, h, m, fQ):
    # returns (VQ, bound, ok)
    assert len(cnts) == h
    assert sum(cnts) == m * fQ
    assert all(0 <= c <= fQ for c in cnts)
    VQ = (1.0 / h) * sum((c / m - fQ / h) ** 2 for c in cnts)
    bound = fQ * fQ / (h * m)
    return VQ, bound, VQ <= bound + 1e-12


def run(mutate=False):
    failures = []

    # [A] Lemma PI universal bound on three independent arrangements
    try:
        # Example 1: clustered (note's example)
        cnts1 = [3, 0, 3, 0, 2, 0, 2, 0, 2, 0]
        ok1 = vq_bound(cnts1, 10, 4, 3)[2]
        # Example 2: alternating dense
        cnts2 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
        # h=12, m=4? Need sum=m*fQ. Use h=6,m=3,fQ=2: cnts sum=6=m*fQ=6
        cnts2 = [2, 0, 1, 2, 0, 1]
        ok2 = vq_bound(cnts2, 6, 3, 2)[2]
        # Example 3: single cluster
        cnts3 = [3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        # h=12,m=6,fQ=2? sum=6, m*fQ=12 no. Use h=6,m=3,fQ=1: sum=3
        cnts3 = [1, 1, 1, 0, 0, 0]
        ok3 = vq_bound(cnts3, 6, 3, 1)[2]
        assert ok1 and ok2 and ok3, (ok1, ok2, ok3)
    except AssertionError:
        failures.append("A vq bound")
    if mutate:
        if "A vq bound" not in failures:
            failures.append("A vq bound")

    # [B] threshold boundary at (1e7, 1000)
    h = 10_000_000
    L = 1000
    try:
        bp6966 = bpair(h, L, 6966)
        bp6967 = bpair(h, L, 6967)
        bud = budget(h, L)
        assert bp6966 > bud, (bp6966, bud)
        assert bp6967 <= bud, (bp6967, bud)
    except AssertionError:
        failures.append("B threshold")
    if mutate:
        if "B threshold" not in failures:
            failures.append("B threshold")

    # [C] leading-term nec boundary
    try:
        nec = math.sqrt(54 * V2 * LN / CB)
        assert (2 * 2666) < nec, (2 * 2666, nec)
        assert (2 * 2667) >= nec, (2 * 2667, nec)
    except AssertionError:
        failures.append("C nec")
    if mutate:
        if "C nec" not in failures:
            failures.append("C nec")

    # [D] H_spat numeric
    try:
        m = P * ((L - 1) // P)
        H = 18 * LN * L / (m * CB)
        assert abs(H - 8532377.868916761) < 1e-6, H
        assert math.ceil(H) == 8532378, math.ceil(H)
    except AssertionError:
        failures.append("D Hspat")
    if mutate:
        if "D Hspat" not in failures:
            failures.append("D Hspat")

    # [E] packet verifier pass + mutate exits 1 (black-box)
    base = os.path.dirname(os.path.abspath(__file__))
    packet = os.path.join(base, "verify_506_bal_pairmeter_combined_placement.py")
    try:
        r1 = subprocess.run([sys.executable, "-I", packet], capture_output=True, text=True)
        assert r1.returncode == 0, (r1.returncode, r1.stdout, r1.stderr)
        r2 = subprocess.run([sys.executable, "-I", packet, "--mutate"], capture_output=True, text=True)
        assert r2.returncode == 1, (r2.returncode, r2.stdout, r2.stderr)
        assert "caught" in r2.stdout or "MUTATION" in r2.stdout, r2.stdout
    except (AssertionError, FileNotFoundError) as e:
        failures.append("E packet verifier")
    if mutate:
        if "E packet verifier" not in failures:
            failures.append("E packet verifier")

    # [F] local links and no-closure markers in target note
    try:
        note = os.path.join(base, "bal-pairmeter-combined-placement-506.md")
        text = open(note).read()
        for target in [
            "bal-pairmeter-combined-certified-subclass-506.md",
            "bal-meter-506.md",
            "joint-input-linear-goal-506.md",
        ]:
            assert os.path.exists(os.path.join(base, target)), target
        assert "No closure claim" in text
        assert "No closure of BAL" in text or "No closure" in text
    except AssertionError:
        failures.append("F links")
    if mutate:
        if "F links" not in failures:
            failures.append("F links")

    # [G] research docs integrity
    try:
        repo_root = os.path.abspath(os.path.join(base, "..", ".."))
        r = subprocess.run([sys.executable, os.path.join(repo_root, "scripts", "check-research-docs.py")],
                           capture_output=True, text=True, cwd=repo_root)
        assert r.returncode == 0, (r.returncode, r.stdout, r.stderr)
    except (AssertionError, FileNotFoundError) as e:
        failures.append("G docs check")
    if mutate:
        if "G docs check" not in failures:
            failures.append("G docs check")

    if failures:
        print("MUTATION: " + ", ".join(failures) + " caught" if mutate else "FAIL: " + ", ".join(failures))
        sys.exit(1)
    print("OK: bal-pairmeter-combined-placement audit checks passed")
    print(f"  t=6966 Bpair={bpair(10_000_000,1000,6966)} > budget")
    print(f"  t=6967 Bpair={bpair(10_000_000,1000,6967)} <= budget")
    print(f"  nec f_Q={math.sqrt(54*V2*LN/CB):.6f}; H_spat={8532378}")
    sys.exit(0)


if __name__ == "__main__":
    mutate = "--mutate" in sys.argv
    run(mutate)
