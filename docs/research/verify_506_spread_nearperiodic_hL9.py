#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL9-506 (h=L, M2, epsilon=1/20).

Checks the cross-symbol label-anchored lag-1 pair-count statistic package that
breaks the hL7 period-4 relabeling family, with explicit finite-sample bound.
Stdlib only; python3 -I; exact integer/Fraction comparisons.  --mutate flips
one assertion and exits 1.
"""
from __future__ import annotations

import argparse
import math
import random
from fractions import Fraction

EPS = Fraction(1, 20)
Q = 4
ALPH = ("A", "C", "G", "T")


def mutate_active() -> bool:
    p = argparse.ArgumentParser(add_help=False)
    p.add_argument("--mutate", action="store_true")
    return p.parse_known_args()[0].mutate


class Checker:
    def __init__(self, mutate: bool):
        self.mutate = mutate
        self.flipped = False
        self.ok = True

    def __call__(self, name: str, ok: bool, mutate_one: str | None = None) -> bool:
        if self.mutate and (mutate_one == name) and not self.flipped:
            ok = not ok
            self.flipped = True
        if not ok:
            print(f"FAIL: {name}")
            self.ok = False
            return False
        return True


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and any(rot(a, r) == b for r in range(len(a)))


def hist(s: str) -> tuple[int, ...]:
    return tuple(s.count(c) for c in ALPH)


def D_eff(s: str) -> int:
    return len(s) - max(hist(s))


def channel_prob(out_c: str, in_a: str) -> Fraction:
    if out_c == in_a:
        return Fraction(1, 1) - EPS
    return EPS / Fraction(Q - 1, 1)


def m_ab(s: str, d: int = 1) -> dict[tuple[str, str], int]:
    L = len(s)
    d %= L
    m = {(a, b): 0 for a in ALPH for b in ALPH}
    for j in range(L):
        m[(s[j], s[(j + d) % L])] += 1
    return m


def EN_matrix(s: str, d: int = 1) -> dict[tuple[str, str], Fraction]:
    L = len(s)
    m = m_ab(s, d)
    M: dict[tuple[str, str], Fraction] = {}
    for x in ALPH:
        for y in ALPH:
            total = Fraction(0)
            for a in ALPH:
                for b in ALPH:
                    total += m[(a, b)] * channel_prob(x, a) * channel_prob(y, b)
            M[(x, y)] = total
    return M


def N_xy(ystr: str, x: str, y: str, d: int = 1) -> int:
    L = len(ystr)
    d %= L
    return sum(1 for j in range(L) if ystr[j] == x and ystr[(j + d) % L] == y)


def sample_read(S: str, rng: random.Random) -> str:
    L = len(S)
    r = rng.randrange(L)
    out = []
    for j in range(L):
        a = S[(r + j) % L]
        u = rng.random()
        # symmetric substitution: keep with 1-eps, else uniform among other 3
        if u < float(1 - EPS):
            out.append(a)
        else:
            others = [c for c in ALPH if c != a]
            out.append(others[rng.randrange(Q - 1)])
    return "".join(out)


CYCLES = [
    ("A", "C", "G", "T"),
    ("A", "C", "T", "G"),
    ("A", "G", "C", "T"),
    ("A", "G", "T", "C"),
    ("A", "T", "C", "G"),
    ("A", "T", "G", "C"),
]


def genome_for_cycle(cyc: tuple[str, ...], L: int) -> str:
    assert L % 4 == 0
    return (''.join(cyc) * (L // 4))


def maxdiff_matrix(A: dict[tuple[str, str], Fraction], B: dict[tuple[str, str], Fraction]) -> Fraction:
    return max(abs(A[k] - B[k]) for k in A)


def main() -> None:
    chk = Checker(mutate_active())

    # 1. Binary projection (hL8 Lemma 1)
    for a in ALPH:
        for c in ALPH:
            v = channel_prob(c, a)
            if a == c:
                chk("binary keep", v == Fraction(19, 20), "binary keep")
            else:
                chk("binary flip", v == Fraction(1, 60), "binary flip")
    chk("binary depends on indicator only", all(
        channel_prob("A", "C") == channel_prob("A", "G") == channel_prob("A", "T") == Fraction(1, 60)
        for _ in [0]
    ), None)

    # 2. Family sanity (hL7 family)
    reps = [genome_for_cycle(c, 16) for c in CYCLES]
    chk("family size 6", len(reps) == 6, "family size 6")
    for S in reps:
        chk(f"balanced hist {S[:4]}", hist(S) == (4, 4, 4, 4), None)
        chk(f"D_eff {S[:4]}", D_eff(S) == 12, None)
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            chk(f"not rotation {CYCLES[i]} {CYCLES[j]}", not is_rotation(reps[i], reps[j]), "not rotation")

    # 3. Lag-1 transition matrix is a 4-cycle permutation matrix
    for cyc in CYCLES:
        S = genome_for_cycle(cyc, 16)
        m = m_ab(S, 1)
        for i in range(4):
            a = cyc[i]
            b = cyc[(i + 1) % 4]
            chk(f"edge {cyc} {a}->{b}", m[(a, b)] == 4, "edge count")
        chk(f"row sums {cyc}", all(sum(m[(a, b)] for b in ALPH) == 4 for a in ALPH), None)
        chk(f"col sums {cyc}", all(sum(m[(a, b)] for a in ALPH) == 4 for b in ALPH), None)
        chk(f"total {cyc}", sum(m.values()) == 16, None)

    # 4. Expected matrix two-value formula (proved algebraically in note)
    # For edge (x,y): (L/4)*(f(x,x)*f(y,y) + 3*f(x,z)*f(y,z')) = (L/4)*(271/300)
    # For non-edge: (L/4)*(f(x,x)*f(y,not y edge target) + sum other) = (L/4)*(29/900)
    p_edge_unit = Fraction(19, 20) * Fraction(19, 20) + Fraction(3, 1) * Fraction(1, 60) * Fraction(1, 60)
    p_non_unit = Fraction(19, 20) * Fraction(1, 60) + Fraction(1, 60) * (Fraction(19, 20) + Fraction(2, 1) * Fraction(1, 60))
    chk("p_edge_unit", p_edge_unit == Fraction(271, 300), "p_edge_unit")
    chk("p_non_unit", p_non_unit == Fraction(29, 900), "p_non_unit")
    sep_unit = p_edge_unit - p_non_unit
    chk("sep_unit", sep_unit == Fraction(196, 225), "sep_unit")

    for L in [16, 20, 32, 64, 100]:
        chk(f"L divisible by 4 ({L})", L % 4 == 0, None)
        for cyc in CYCLES:
            S = genome_for_cycle(cyc, L)
            M = EN_matrix(S, 1)
            edge_set = {(cyc[i], cyc[(i + 1) % 4]) for i in range(4)}
            for x in ALPH:
                for y in ALPH:
                    expected = Fraction(L, 4) * (p_edge_unit if (x, y) in edge_set else p_non_unit)
                    chk(f"two-value L={L} {''.join(cyc)} {x}->{y}", M[(x, y)] == expected, "two-value")

    # 5. Pairwise separation: min max-coordinate diff is 49L/225
    for L in [16, 20, 32, 64]:
        mats = [EN_matrix(genome_for_cycle(cyc, L), 1) for cyc in CYCLES]
        min_sep = None
        for i in range(len(mats)):
            for j in range(i + 1, len(mats)):
                md = maxdiff_matrix(mats[i], mats[j])
                chk(f"pair sep == 49L/225 L={L} {i},{j}", md == Fraction(49 * L, 225), "pair sep")
                if min_sep is None or md < min_sep:
                    min_sep = md
        chk(f"min sep L={L}", min_sep == Fraction(49 * L, 225), "min sep")

    # 6. Same-symbol diagonal is constant across family (hL8 consistency)
    for L in [16, 32]:
        for x in ALPH:
            vals = []
            for cyc in CYCLES:
                S = genome_for_cycle(cyc, L)
                vals.append(EN_matrix(S, 1)[(x, x)])
            chk(f"same-symbol constant L={L} {x}", len(set(vals)) == 1, "same-symbol constant")
            chk(f"same-symbol value L={L} {x}", vals[0] == Fraction(29 * L, 3600), "same-symbol value")

    # 7. Finite-sample Hoeffding bound arithmetic
    # P(wrong) <= 16 coords * 2 * exp(-2*n*(Delta_sep/2)^2 / L^2) = 32*exp(-n*Delta^2/2)
    # Delta = 49/225 (per L)
    Delta = Fraction(49, 225)
    coeff = Delta * Delta / 2
    chk("Delta", Delta == Fraction(49, 225), "Delta")
    chk("coeff", coeff == Fraction(2401, 101250), "coeff")
    for delta, expected_ceil in [(Fraction(1, 8), 234), (Fraction(1, 100), 341)]:
        n_needed = math.log(32 / float(delta)) / float(coeff)
        chk(f"n(delta={delta}) ceil", math.ceil(n_needed) == expected_ceil, "n ceil")
        # verify the bound itself
        bound = 32 * math.exp(-math.ceil(n_needed) * float(coeff))
        chk(f"bound <= delta ({delta})", bound <= float(delta), "bound <= delta")

    # 8. Monte Carlo sanity (not the proof): nearest-mean decision rule on family
    rng = random.Random(506_009)
    L = 16
    mats = [EN_matrix(genome_for_cycle(cyc, L), 1) for cyc in CYCLES]
    n_reads = 400
    errors = 0
    trials = 60  # 10 per representative
    for idx, cyc in enumerate(CYCLES):
        S = genome_for_cycle(cyc, L)
        for _ in range(10):
            # empirical mean matrix
            emp = {(x, y): Fraction(0) for x in ALPH for y in ALPH}
            for _r in range(n_reads):
                Y = sample_read(S, rng)
                for x in ALPH:
                    for y in ALPH:
                        emp[(x, y)] += N_xy(Y, x, y, 1)
            for k in emp:
                emp[k] = emp[k] / n_reads
            # nearest-mean by L-infinity
            best = min(range(len(mats)), key=lambda i: maxdiff_matrix(emp, mats[i]))
            if best != idx:
                errors += 1
    chk("Monte Carlo errors (sanity, n=400, 60 trials)", errors == 0, "monte carlo")

    # 9. O(L) accounting sanity
    # 16 counters, 1 pass over L positions: 16 increments total? no, 1 per position.
    # Per position we increment exactly 1 counter (x,y)=(Y_j,Y_{j+1}).
    L = 64
    Y = "ACGT" * 16
    counts = {(x, y): 0 for x in ALPH for y in ALPH}
    touched = 0
    for j in range(L):
        counts[(Y[j], Y[(j + 1) % L])] += 1
        touched += 1
    chk("one increment per position", touched == L, "one increment")
    chk("sum counts == L", sum(counts.values()) == L, "sum counts")

    if not chk.ok:
        raise SystemExit(1)
    if chk.mutate and not chk.flipped:
        print("FAIL: --mutate requested but no assertion was flipped")
        raise SystemExit(1)
    if chk.mutate:
        print("verify_506_spread_nearperiodic_hL9: mutate-check OK (one assertion flipped)")
    else:
        print("verify_506_spread_nearperiodic_hL9: OK")


if __name__ == "__main__":
    main()
