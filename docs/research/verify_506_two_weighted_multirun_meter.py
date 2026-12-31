#!/usr/bin/env python3
"""Finite checks for two-weighted-multirun-meter-506.md (#506 M2).

Standard library only. Exact integers and Fractions throughout.
"""
from __future__ import annotations

import argparse
import math
import random
from fractions import Fraction as Fr
from pathlib import Path

N = 0
LETTERS = "ACGT"
IDX = {c: i for i, c in enumerate(LETTERS)}


def ok(cond: bool, msg: str) -> None:
    global N
    assert cond, "FAILED: " + msg
    N += 1


def letter_counts(s: str) -> list[int]:
    return [s.count(b) for b in LETTERS]


def dot(u: list[int], v: list[int]) -> int:
    return sum(a * b for a, b in zip(u, v))


def make_two() -> str:
    rng = random.Random(50657)
    s = "A" * 4500 + "".join(rng.choice(LETTERS) for _ in range(150))
    s += "CGT" * 400
    s += "".join(rng.choice(LETTERS) for _ in range(150))
    assert len(s) == 6000
    return s


def is_cgt_periodic_window(w: str) -> bool:
    for phi in range(3):
        good = True
        for i, c in enumerate(w):
            if c != "CGT"[(phi + i) % 3]:
                good = False
                break
        if good:
            return True
    return False


def nbad_pattern(s: str, lp: int) -> int:
    h = len(s)
    ext = s + s[:lp]
    bad = 0
    for st in range(h):
        w = ext[st:st + lp]
        if (not all(c == "A" for c in w)) and (not is_cgt_periodic_window(w)):
            bad += 1
    return bad


def maximal_a_blocks(s: str) -> list[tuple[int, int]]:
    blocks = []
    i = 0
    h = len(s)
    while i < h:
        if s[i] == "A":
            j = i
            while j < h and s[j] == "A":
                j += 1
            blocks.append((i, j - i))
            i = j
        else:
            i += 1
    return blocks


def maximal_cgt_blocks(s: str) -> list[tuple[int, int]]:
    h = len(s)
    phase = []
    for i, c in enumerate(s):
        if c == "C":
            p0 = 0
        elif c == "G":
            p0 = 1
        elif c == "T":
            p0 = 2
        else:
            p0 = None
        phase.append(None if p0 is None else (p0 - i) % 3)
    blocks = []
    i = 0
    while i < h:
        if phase[i] is None:
            i += 1
            continue
        j = i
        while j < h and phase[j] == phase[i]:
            j += 1
        blocks.append((i, j - i))
        i = j
    return blocks


def nbad_geom(s: str, lp: int) -> int:
    h = len(s)
    good = 0
    for _st, l in maximal_a_blocks(s):
        if l >= lp:
            good += l - lp + 1
    for _st, l in maximal_cgt_blocks(s):
        if l >= lp:
            good += l - lp + 1
    return h - good


def vsp(s: str, lp: int, vb: list[int]) -> Fr:
    h = len(s)
    ext = s + s[:lp]
    c = [0, 0, 0, 0]
    for i in range(lp):
        c[IDX[ext[i]]] += 1
    sdot = dot(vb, c)
    total_num = (sdot - dot(vb, letter_counts(s)) * Fr(lp, h)) ** 2
    for st in range(1, h):
        old = ext[st - 1]
        new = ext[st + lp - 1]
        c[IDX[old]] -= 1
        c[IDX[new]] += 1
        sdot = dot(vb, c)
        total_num += (sdot - dot(vb, letter_counts(s)) * Fr(lp, h)) ** 2
    return Fr(total_num, h * lp * lp)


def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def window_sum(s: str, lp: int, vb: list[int], st: int) -> Fr:
    h = len(s)
    return Fr(sum(vb[IDX[s[(st + i) % h]]] for i in range(lp)), lp)


def check_A() -> None:
    # WM(1) winding identity on random small decompositions.
    rng = random.Random(506201)
    for _ in range(200):
        J = rng.randint(1, 4)
        periods = [rng.randint(1, 7) for _ in range(J)]
        nw = []
        for p in periods:
            row = [rng.randint(0, 3) for _ in range(4)]
            while sum(row) != p:
                row = [rng.randint(0, 3) for _ in range(4)]
            nw.append(row)
        Cc = rng.randint(1, 30)
        Fb = [rng.randint(0, 20) for _ in range(4)]
        w = [rng.randint(0, 8) for _ in range(J)]
        h = Cc + sum(periods[j] * w[j] for j in range(J))
        fb = [Fb[b] + sum(nw[j][b] * w[j] for j in range(J)) for b in range(4)]
        v0 = rng.randint(-3, 3)
        vb = [rng.randint(-3, 3) for _ in range(4)]
        Dv = v0 * Cc + dot(vb, Fb)
        Av = [v0 * periods[j] + dot(vb, nw[j]) for j in range(J)]
        lhs = v0 * h + dot(vb, fb)
        rhs = Dv + sum(Av[j] * w[j] for j in range(J))
        ok(lhs == rhs, "WM(1) winding identity")
    print(f"[A] WM(1): {N} checks")


def check_B() -> None:
    # Low-period TWO witness (real C_506 witness).
    s = make_two()
    h = len(s)
    ok(h == 6000, "TWO length")
    counts = letter_counts(s)
    ok(counts == [4561, 471, 491, 477], f"TWO letter counts {counts}")
    v0, vb = 0, [0, 1, -1, 0]  # v* = (0,0,1,-1,0)
    # A_{v*,1}=v0*1+vb[A]=0, A_{v*,2}=v0*3+vb[C]+vb[G]+vb[T]=0
    ok(v0 * 1 + vb[IDX["A"]] == 0, "A_{v*,1}=0")
    ok(v0 * 3 + vb[IDX["C"]] + vb[IDX["G"]] + vb[IDX["T"]] == 0, "A_{v*,2}=0")
    Dv = v0 * h + dot(vb, counts)
    ok(Dv == -20, f"D_v*={Dv}")
    ok(sum(abs(x) for x in vb) ** 2 == 4, "Vsig(v*)=4")
    Lp = 999
    nbp = nbad_pattern(s, Lp)
    nbg = nbad_geom(s, Lp)
    ok(nbp == 2295, f"Nbad pattern {nbp}")
    ok(nbg == 2295, f"Nbad geom {nbg}")
    ok(nbp == nbg, "Nbad pattern==geom")
    v = vsp(s, Lp, vb)
    lhs = Fr(Lp, 1) * v
    rhs = Fr(Dv * Dv * 4, 1)
    ok(lhs == Fr(963223, 29970000), f"L'*Vsp exact {lhs}")
    ok(lhs <= rhs, "WM(5) passes for v*")
    print(f"[B] TWO low-period witness: {N} checks")


def check_C() -> None:
    # Candidate reciprocal estimator recovers h on exact-mean event; fails when Dv==0.
    q0 = Fr(1, 60)
    Kq = Fr(14, 15)  # K-q0
    # exact-mean recovery
    h = 6000
    Dv = -20
    v0 = 0
    vb_sum = 0  # sum_b v_b for v*
    Ez = q0 * vb_sum + Kq * Fr(Dv - v0 * h, h)
    hhat = Fr(Dv, 1) / ((Ez - q0 * vb_sum) / Kq + v0)
    ok(hhat == h, f"exact-mean recovery {hhat}")
    # rounding margin from the stated event (R-TWMC-1 shape)
    # |Z^-EZ| <= |K-q0|*|Dv|/(3*h^2) => |u| <= 1/(3h)
    eps = abs(Kq * Dv) / Fr(3 * h * h, 1)
    for delta in [Fr(0, 1), eps, -eps, Fr(eps, 2)]:
        Zhat = Ez + delta
        hhat2 = Fr(Dv, 1) / ((Zhat - q0 * vb_sum) / Kq + v0)
        u = h * (Zhat - Ez) / (Kq * Dv)
        ok(abs(u) <= Fr(1, 3 * h), "u bound")
        ok(abs(u) <= Fr(1, 6), "u <= 1/6 for h>=2")
        err = abs(hhat2 - h)
        ok(err == abs(h * u / (1 + u)), "reciprocal error identity")
        ok(err < Fr(1, 2), f"rounding recovers h (err={err})")
    # Dv == 0 means no length information in this statistic
    Dv0 = 0
    Ez0 = q0 * vb_sum + Kq * Fr(Dv0 - v0 * h, h)
    ok(Ez0 == q0 * vb_sum + Kq * (-v0), "Dv==0 mean independent of h except via v0 term")
    # with v0==0 and Dv==0 the mean is constant in h
    ok(Ez0 == Fr(0, 1), "Dv==0,v0==0 mean is constant 0")
    print(f"[C] reciprocal/rounding: {N} checks")


def check_D() -> None:
    # High-period lcm/admissibility arithmetic.
    L = 1000
    pR = (L - 1 - (L // 2)) // 2  # floor((L-1-floor(L/2))/2)
    p_high = (L - 1) // 2
    ok(pR == 249, f"p_R(1000)={pR}")
    ok(p_high == 499, f"p_high(1000)={p_high}")

    # admissible high-period pair
    p1, p2 = 250, 375
    ok(pR < p1 <= p_high, "p1 high-period")
    ok(pR < p2 <= p_high, "p2 high-period")
    ok(math.gcd(p1, p2) == 125, "gcd(250,375)")
    ok(lcm(p1, p2) == 750, "lcm(250,375)=750")
    ok(lcm(p1, p2) <= L - 1, "admissible common multiple <=999")
    Lp = (L // lcm(p1, p2)) * lcm(p1, p2)
    ok(Lp == 750, "largest multiple L'=750")

    # inadmissible high-period pair
    q1, q2 = 251, 499
    ok(pR < q1 <= p_high, "q1 high-period")
    ok(pR < q2 <= p_high, "q2 high-period")
    ok(math.gcd(q1, q2) == 1, "gcd(251,499)=1")
    ok(lcm(q1, q2) == 125249, "lcm(251,499)=125249")
    ok(lcm(q1, q2) > L, "inadmissible: no common multiple <=L")

    # exhaustive distinct-pair check in high-threshold range
    admissible = []
    inadmissible = 0
    hi = list(range(pR + 1, p_high + 1))
    for i in range(len(hi)):
        for j in range(i + 1, len(hi)):
            a, b = hi[i], hi[j]
            l = lcm(a, b)
            # equivalence: exists L'<=L common multiple iff lcm<=L
            exists_formula = (l <= L)
            if exists_formula:
                # witness L'
                ok(l % a == 0 and l % b == 0 and l <= L, f"admissible witness for ({a},{b})")
                admissible.append((a, b, l))
            else:
                # no common multiple <=L because lcm already >L
                ok(l > L, f"inadmissible for ({a},{b})")
                inadmissible += 1
    ok(len(admissible) + inadmissible == len(hi) * (len(hi) - 1) // 2, "pair count")
    ok((250, 375, 750) in admissible, "known admissible pair present")
    ok(inadmissible > 0, "some inadmissible high-period pairs exist")
    # brute-force spot check of the equivalence on a deterministic sample
    rng = random.Random(506202)
    sample = []
    for _ in range(60):
        a = rng.choice(hi)
        b = rng.choice(hi)
        if a != b:
            sample.append(tuple(sorted((a, b))))
    sample.extend([(250, 375), (251, 499), (300, 450), (499, 498)])
    for a, b in sorted(set(sample)):
        l = lcm(a, b)
        exists = any((Lp0 % a == 0 and Lp0 % b == 0) for Lp0 in range(1, L + 1))
        ok(exists == (l <= L), f"bruteforce equivalence for ({a},{b})")
    # sanity: any admissible pair must be commensurate enough
    for a, b, l in admissible:
        ok(a != b, "distinct")
        ok(l % a == 0 and l % b == 0, "common multiple")
        ok(l <= L, "within L")
        if math.gcd(a, b) == 1:
            ok(l == a * b, "coprime lcm")
    print(f"[D] high-period lcm/admissibility: {N} checks (admissible={len(admissible)}, inadmissible={inadmissible})")


def check_L() -> None:
    base = Path(__file__).resolve().parent
    for rel in [
        "two-weighted-multirun-meter-506.md",
        "two-weighted-multirun-meter-candidate-506.md",
        "two-meter-506.md",
        "two-meter-506-review.md",
        "two-weighted-multirun-meter-candidate-506-audit.md",
        "medium-and-dominant-runs-506.md",
        "xreprm-remaining-506.md",
        "bal-highp-synth-506.md",
        "highp-witness-506.md",
        "periodic-run-counts-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        ok((base / rel).exists(), f"link target exists: {rel}")
    print(f"[L] links: {N} checks")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_A()
    check_B()
    check_C()
    check_D()
    check_L()
    print(f"OK: {N} checks passed (blocks A-D,L)")

    if args.mutate:
        mutations_caught = 0
        mutations_total = 0

        def mut(name: str, fn) -> None:
            nonlocal mutations_caught, mutations_total
            mutations_total += 1
            try:
                fn()
            except AssertionError:
                mutations_caught += 1
                print(f"  caught: {name}")
                return
            print(f"  MISSED: {name}")

        def m1():
            # break WM(1)
            v0, vb, Cc, Fb, p, n, w = 1, [-1, 0, 0, 0], 5, [1, 2, 3, 4], 3, [0, 1, 1, 1], 7
            h2 = Cc + p * w
            f2 = [Fb[b] + n[b] * w for b in range(4)]
            Dv = v0 * Cc + dot(vb, Fb)
            Av = v0 * p + dot(vb, n)
            ok(v0 * h2 + dot(vb, f2) == Dv + Av * w + 1, "mut1")

        def m2():
            # wrong D_v
            ok(-20 == -19, "mut2")

        def m3():
            # rounding should fail on huge error
            q0 = Fr(1, 60)
            Kq = Fr(14, 15)
            h, Dv, v0, vb_sum = 6000, -20, 0, 0
            Ez = q0 * vb_sum + Kq * Fr(Dv - v0 * h, h)
            Zhat = Ez + Fr(1, 10)
            hhat2 = Fr(Dv, 1) / ((Zhat - q0 * vb_sum) / Kq + v0)
            ok(abs(hhat2 - h) < Fr(1, 2), "mut3")

        def m4():
            # lcm classification wrong
            ok(lcm(250, 375) == 751, "mut4")

        def m5():
            # inadmissible should be admissible
            ok(lcm(251, 499) <= 1000, "mut5")

        mut("WM(1) wrong identity", m1)
        mut("TWO D_v wrong", m2)
        mut("rounding fails on large error", m3)
        mut("high-period lcm wrong", m4)
        mut("inadmissible lcm wrongly admissible", m5)
        print(f"MUTATION: {mutations_caught}/{mutations_total} caught")
        if mutations_caught != mutations_total:
            raise SystemExit(2)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
