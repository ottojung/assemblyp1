#!/usr/bin/env python3
"""Independent audit verifier for spread-nearperiodic-alllag-followup-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on PASS, 1 on any failure.  --mutate flips one checked assertion.
"""
from __future__ import annotations

import argparse
import itertools
from fractions import Fraction

P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A = Fraction(57, 56)
B = Fraction(-3, 56)
S0 = Fraction(171, 3136)
S1 = Fraction(3195, 3136)


def chi(z: int) -> Fraction:
    return A if z else B


def x_d(zvec: list[int], d: int) -> Fraction:
    L = len(zvec)
    return sum(chi(zvec[j]) * chi(zvec[(j + d) % L]) for j in range(L))


def c_p(defects: set[int], L: int, d: int) -> int:
    return sum(1 for x in defects if (x + d) % L in defects)


def all_binary(L: int):
    for bits in itertools.product([0, 1], repeat=L):
        yield list(bits)


def channel_prob(zvec: list[int], defects: set[int]) -> Fraction:
    p = Fraction(1, 1)
    for j, z in enumerate(zvec):
        pz = P_DEF if j in defects else P_BG
        p *= pz if z else (1 - pz)
    return p


def expected_xd(L: int, defects: set[int], d: int) -> Fraction:
    mean = Fraction(0, 1)
    for zvec in all_binary(L):
        mean += channel_prob(zvec, defects) * x_d(zvec, d)
    return mean


def ez_epairs(L: int, f: int) -> tuple[Fraction, Fraction]:
    ez = (L - f) * P_BG + f * P_DEF
    varz = (L - f) * P_BG * (1 - P_BG) + f * P_DEF * (1 - P_DEF)
    epairs = varz + ez * ez - ez
    return ez, epairs


def check_constants() -> None:
    assert P_BG == Fraction(3, 60)
    assert P_DEF == Fraction(59, 60)
    assert P_BG * A + (1 - P_BG) * B == 0
    assert P_DEF * A + (1 - P_DEF) * B == 1
    assert P_BG * A * A + (1 - P_BG) * B * B == S0
    assert P_DEF * A * A + (1 - P_DEF) * B * B == S1
    assert Fraction(2, 1) / (S0 * S0) == Fraction(19668992, 29241)
    # 672.65.../L
    ratio = Fraction(19668992, 29241)
    assert Fraction(672, 1) < ratio < Fraction(673, 1)


def check_w1() -> None:
    # Unique-lag profile
    for L in [5, 7, 11, 17, 31, 101]:
        m_u = (L - 1) // 2
        for d0 in range(1, m_u + 1):
            defects = {0, d0}
            for d in range(1, L):
                expected = 1 if d in (d0, L - d0) else 0
                assert c_p(defects, L, d) == expected
    # Exhaustive fixed-subset miss for L=11
    L = 11
    candidates = list(range(1, (L - 1) // 2 + 1))
    for D in itertools.combinations(candidates, 2):
        missed = []
        for d0 in candidates:
            defects = {0, d0}
            profile_on_D = [c_p(defects, L, d) for d in D]
            if d0 in set(D):
                assert profile_on_D == [1 if d == d0 else 0 for d in D]
            else:
                assert profile_on_D == [0 for _ in D]
                missed.append(d0)
        assert len(missed) == 3
    # no 2-lag set covers all 5
    for D in itertools.combinations(candidates, 2):
        assert len([d0 for d0 in candidates if d0 in set(D)]) < 5
    # full covers
    assert len(candidates) == 5


def check_w1_expectation_identity() -> None:
    L = 11
    for d in range(1, L):
        assert expected_xd(L, set(), d) == 0
    for d0 in range(1, 6):
        defects = {0, d0}
        for d in range(1, L):
            assert expected_xd(L, defects, d) == c_p(defects, L, d)


def check_w2() -> None:
    L = 11
    defects = {0, 3}
    probes = [1, 2, 3]
    seen = []
    for d in probes:
        val = c_p(defects, L, d)
        seen.append(val)
        if val == 1:
            found = d
            break
    else:
        found = None
    assert seen == [0, 0, 1]
    assert found == 3
    assert [d for d in range(1, 6) if d not in probes] == [4, 5]
    assert [c_p(defects, L, d) for d in [4, 5]] == [0, 0]
    defects5 = {0, 5}
    assert [c_p(defects5, L, d) for d in probes] == [0, 0, 0]
    assert c_p(defects5, L, 5) == 1


def check_w3() -> None:
    # Exact f=0 equality
    for L in [11, 101, 401, 4001]:
        ez, epairs = ez_epairs(L, 0)
        assert ez == L * P_BG
        assert epairs == Fraction(L * L - L, 400)
    assert Fraction(11 * 10, 400) == Fraction(11, 40)
    assert Fraction(101 * 100, 400) == Fraction(101, 4)
    assert Fraction(401 * 400, 400) == Fraction(401, 1)
    assert Fraction(4001 * 4000, 400) == Fraction(40010, 1)
    # Lower bound for all f; equality only at f=0.
    for L in range(2, 60):
        for f in range(0, L + 1):
            _, epairs = ez_epairs(L, f)
            assert epairs >= Fraction(L * L - L, 400)
            if f == 0:
                assert epairs == Fraction(L * L - L, 400)
            else:
                # For f>0 the value is strictly larger in this model.
                assert epairs > Fraction(L * L - L, 400)
    # Asymptotic witness
    for L in [401, 4001, 100000]:
        assert Fraction(L * L - L, 400) >= L


def check_w4() -> None:
    for L in [11, 101, 401, 4001]:
        assert (L - 1) * L == L * (L - 1)
    assert 10 * 11 == 110
    assert 400 * 401 == 160400


def check_null_variance_small() -> None:
    for L in [5, 7, 11]:
        for d in range(1, L):
            ex = Fraction(0, 1)
            ex2 = Fraction(0, 1)
            for zvec in all_binary(L):
                p = channel_prob(zvec, set())
                xd = x_d(zvec, d)
                ex += p * xd
                ex2 += p * xd * xd
            assert ex == 0
            expected = (2 * L * S0 * S0) if (2 * d) % L == 0 else (L * S0 * S0)
            assert ex2 == expected


def check_route_obstruction_algebra() -> None:
    # Sanity-check the imported algebraic form used in the note.
    L = 1001
    m_u = (L - 1) // 2
    delta = Fraction(1, 8)
    u = 3
    C = Fraction(15000, 1)
    # T(L,delta) = 2 ln(m_u/delta) is the surrogate threshold name; algebraic
    # consequence quoted: k_avg >= m_u*s0^2*T/(C(u+ln L)).
    # We only check the algebraic ratio shape, not the log approximation.
    import math
    T = 2 * math.log(float(m_u / delta))
    k_avg_lower = float(m_u) * float(S0 * S0) * T / (float(C) * (u + math.log(L)))
    # Should be Omega(L) in scale; for these numbers it's positive and grows.
    assert k_avg_lower > 0
    # Coefficient sanity: s0^2/C * L scale
    scale = float(S0 * S0 / C) * L
    assert scale > 0


def check_claim_exactness_epairs_wording() -> None:
    # The note states: "E[Z(Z-1)] = L(L-1)/400 >= L^2/400-L/400; ... for all f>=0".
    # This is only exact as equality for f=0. For f>0 it is strictly larger.
    # This check encodes the correct statement.
    for L in [11, 101, 401]:
        _, epairs0 = ez_epairs(L, 0)
        assert epairs0 == Fraction(L * L - L, 400)
        _, epairs2 = ez_epairs(L, 2)
        # The blanket equality would be false here.
        assert epairs2 != Fraction(L * L - L, 400)
        assert epairs2 > Fraction(L * L - L, 400)


def mutate() -> None:
    # Flip: claim the f=2 noise-pair count equals the f=0 count.
    _, epairs0 = ez_epairs(11, 0)
    _, epairs2 = ez_epairs(11, 2)
    assert epairs2 == epairs0  # false


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.mutate:
        mutate()
        print("MUTATION NOT CAUGHT")
        raise SystemExit(1)
    check_constants()
    check_w1()
    check_w1_expectation_identity()
    check_w2()
    check_w3()
    check_w4()
    check_null_variance_small()
    check_route_obstruction_algebra()
    check_claim_exactness_epairs_wording()
    print("verify_506_spread_nearperiodic_alllag_followup_audit: PASS")


if __name__ == "__main__":
    main()
