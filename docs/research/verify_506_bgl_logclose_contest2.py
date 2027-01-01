#!/usr/bin/env python3
"""Stdlib verifier for docs/research/bgl-logclose-contest2-506.md.

Certified cheap contest for the uniform same-pair subclass of E_2(L), plus a
fail-closed obstruction for the composition-difference route on
same-composition pairs.  Scope: epsilon = 1/20, B = L.
"""

from __future__ import annotations

import math
import random
import sys
from collections import Counter


def is_primitive(w: str) -> bool:
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def rotations(w: str):
    return {w[i:] + w[:i] for i in range(len(w))}


def profile(S: str, g: str):
    L = len(S)
    vals = []
    for rho in range(L):
        rot = g[rho:] + g[:rho]
        vals.append(sum(1 for a, b in zip(S, rot) if a != b))
    vals.sort()
    return vals


def d_log(L: int) -> float:
    return math.log(L / 0.40) / 1.255


def d2_log(L: int) -> float:
    return math.log((L - 1) / 0.115) / 1.255


def threshold(L: int, t: int, k: int, delta: float) -> int:
    return math.ceil(225 * L * math.log(4 * k / delta) / (98 * t * t))


def run(mutate: bool = False) -> None:
    # [A] constants / formulas
    assert abs(14 / 15 - 0.9333333333333333) < 1e-12
    assert abs(28 / 15 - 1.8666666666666667) < 1e-12
    assert abs(98 / 225 - 0.4355555555555556) < 1e-12

    # [B] Certified witness: uniform same-pair subclass (W_sp)
    S1 = "AATCTCCC"
    g1 = "CCTCTCCC"
    L1 = len(S1)
    x, y = "A", "C"
    assert is_primitive(S1) and is_primitive(g1)
    assert g1 not in rotations(S1)
    prof1 = profile(S1, g1)
    expected_prof1 = [2, 3, 4, 5, 5, 5, 6, 6]
    if mutate:
        expected_prof1 = [2, 3, 4, 5, 5, 5, 6, 7]
    assert prof1 == expected_prof1, (prof1, expected_prof1)
    assert prof1[0] < d_log(L1), (prof1[0], d_log(L1))
    assert prof1[1] < d2_log(L1), (prof1[1], d2_log(L1))

    mism1 = [i for i in range(L1) if S1[i] != g1[i]]
    t1 = len(mism1)
    assert t1 == prof1[0] == 2
    assert all(S1[i] == x and g1[i] == y for i in mism1)

    nx1 = S1.count(x)
    ny1 = S1.count(y)
    assert nx1 == 2 and ny1 == 4

    E_S1 = (14.0 / 15.0) * (nx1 - ny1)
    E_g1 = (14.0 / 15.0) * (nx1 - ny1 - 2 * t1)
    gap1 = E_S1 - E_g1
    assert abs(gap1 - (28.0 / 15.0) * t1) < 1e-9
    m0_1 = (14.0 / 15.0) * (nx1 - ny1 - t1)
    assert abs(m0_1 - (E_S1 + E_g1) / 2.0) < 1e-9

    per_read_err1 = math.exp(-98.0 * t1 * t1 / (225.0 * L1))
    assert 0.0 < per_read_err1 < 1.0
    thr1 = threshold(L1, t1, 16, 1.0 / 8.0)
    assert thr1 == 29, thr1

    # [C] Fail-closed obstruction witness: same-composition (W_sc)
    S2 = "AAAAAACC"
    g2 = "CAAAAACA"
    L2 = len(S2)
    assert is_primitive(S2) and is_primitive(g2)
    assert g2 not in rotations(S2)
    prof2 = profile(S2, g2)
    expected_prof2 = [2, 2, 2, 2, 4, 4, 4, 4]
    if mutate:
        expected_prof2 = [2, 2, 2, 2, 4, 4, 4, 5]
    assert prof2 == expected_prof2, (prof2, expected_prof2)
    assert prof2[0] < d_log(L2)
    assert prof2[1] < d2_log(L2)
    from collections import Counter
    cS2 = Counter(S2)
    cg2 = Counter(g2)
    assert cS2 == cg2, (cS2, cg2)
    for a in "ACGT":
        for b in "ACGT":
            if a == b:
                continue
            gap_ab = (cS2[a] - cS2[b]) - (cg2[a] - cg2[b])
            assert gap_ab == 0, (a, b, gap_ab)

    # [D] Hoeffding exponent arithmetic (general t)
    t = 2
    L = 8
    exponent_multi = -98.0 * t * t / (225.0 * L)
    assert abs(exponent_multi - (-2.0 * ((14.0 / 15.0) * t) ** 2 / (4.0 * L))) < 1e-12

    # [E] Monte Carlo sanity for W_sp
    random.seed(12345)

    def read_expectation_empirical(truth, n_reads=20000):
        total = 0.0
        for _ in range(n_reads):
            phi = random.randrange(L1)
            window = (truth * 2)[phi:phi + L1]
            read = []
            for ch in window:
                if random.random() < 1.0 / 20.0:
                    others = [c for c in "ACGT" if c != ch]
                    read.append(random.choice(others))
                else:
                    read.append(ch)
            read = "".join(read)
            D = read.count(x) - read.count(y)
            total += D
        return total / n_reads

    emp_S = read_expectation_empirical(S1)
    emp_g = read_expectation_empirical(g1)
    assert abs(emp_S - E_S1) < 0.35, (emp_S, E_S1)
    assert abs(emp_g - E_g1) < 0.35, (emp_g, E_g1)
    assert abs((emp_S - emp_g) - gap1) < 0.5, (emp_S - emp_g, gap1)

    if mutate:
        assert False, "mutated check"


def main() -> int:
    mutate = "--mutate" in sys.argv
    try:
        run(mutate=mutate)
    except AssertionError:
        print("MUTATION FAIL" if mutate else "FAIL", file=sys.stderr)
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
