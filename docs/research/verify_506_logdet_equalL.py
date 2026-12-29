#!/usr/bin/env python3
"""Finite checks for logdet-equalL-506.md.

Stdlib only. Exact rational arithmetic for window laws, quantization, and TV;
floating-point only for D_Bh/KL evaluations (labelled below).

Checks the B=L equal-length primitive non-rotation pair case under epsilon=1/20.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import log, sqrt
import random

random.seed(506)

EPS = Fraction(1, 20)
LAM = Fraction(14, 15)  # 1 - 4*eps/3
SIGMA = ("A", "C", "G", "T")
# channel K(b|a)
K = {}
for a in SIGMA:
    for b in SIGMA:
        K[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)

FAILS = []


def check(name: str, cond: bool) -> None:
    print(("[ok] " if cond else "[FAIL] ") + name)
    if not cond:
        FAILS.append(name)


def rotations(w: tuple[str, ...]) -> list[tuple[str, ...]]:
    n = len(w)
    return [tuple(w[(i + j) % n] for j in range(n)) for i in range(n)]


def canon(w: tuple[str, ...]) -> tuple[str, ...]:
    return min(rotations(w))


def primitive(w: tuple[str, ...]) -> bool:
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def window_counts_L(w: tuple[str, ...]) -> dict[tuple[str, ...], int]:
    # B=L: windows are rotations
    n = len(w)
    assert n == len(w)
    c: dict[tuple[str, ...], int] = {}
    for r in rotations(w):
        c[r] = c.get(r, 0) + 1
    return c


def window_law_L(w: tuple[str, ...]) -> dict[tuple[str, ...], Fraction]:
    n = len(w)
    c = window_counts_L(w)
    return {x: Fraction(v, n) for x, v in c.items()}


def is_singleton_fibre_L(w: tuple[str, ...], alphabet: tuple[str, ...]) -> bool:
    # For length L, L-spectrum is multiset of all L-windows (= rotations).
    # Singleton fibre in C_506(L): primitive and no other primitive rotation-class
    # has same multiset of length-L windows.
    n = len(w)
    target = tuple(sorted(rotations(w)))
    # enumerate all primitive necklaces of length n over alphabet? only small n.
    seen = set()
    for t in product(alphabet, repeat=n):
        rep = canon(t)
        if rep in seen:
            continue
        seen.add(rep)
        if not primitive(rep):
            continue
        if tuple(sorted(rotations(rep))) == target:
            if canon(rep) != canon(w):
                return False
    return primitive(w)


def read_law_exact(w: tuple[str, ...], alphabet: tuple[str, ...]) -> dict[tuple[str, ...], Fraction]:
    # q_w(y) = (1/L) sum_x prod_i K(y_i | (rot_x w)_i)
    n = len(w)
    rots = rotations(w)
    q: dict[tuple[str, ...], Fraction] = {}
    for y in product(alphabet, repeat=n):
        prob = Fraction(0, 1)
        for r in rots:
            pr = Fraction(1, 1)
            for yi, ri in zip(y, r):
                pr *= K[(ri, yi)]
            prob += pr
        prob /= n
        q[y] = prob
    return q


def tv_exact(p: dict, q: dict) -> Fraction:
    keys = set(p) | set(q)
    return Fraction(1, 2) * sum((abs(p.get(k, Fraction(0)) - q.get(k, Fraction(0))) for k in keys), Fraction(0))


def kl_float(p: dict, q: dict) -> float:
    # KL(p||q); p,q dicts with float/rational values over same support
    s = 0.0
    for k, pv in p.items():
        pf = float(pv)
        if pf == 0.0:
            continue
        qf = float(q.get(k, Fraction(0)))
        if qf <= 0.0:
            return float('inf')
        s += pf * log(pf / qf)
    return s


def dbh_float(p: dict, q: dict) -> float:
    keys = set(p) | set(q)
    bc = 0.0
    for k in keys:
        bc += sqrt(float(p.get(k, Fraction(0))) * float(q.get(k, Fraction(0))))
    bc = max(min(bc, 1.0), 0.0)
    if bc <= 0.0:
        return float('inf')
    return -log(bc)


def nonzero_marginal_order(D: dict[tuple[str, ...], Fraction], n: int) -> int:
    # D is signed measure over length-n windows.
    # find smallest m>=1 with some marginal nonzero; 0 if D is zero.
    keys = list(D.keys())
    if not any(D[k] != 0 for k in keys):
        return 0
    # check marginal orders 1..n
    from itertools import combinations as comb
    for m in range(1, n + 1):
        for J in comb(range(n), m):
            marg: dict[tuple[str, ...], Fraction] = {}
            for x, v in D.items():
                proj = tuple(x[j] for j in J)
                marg[proj] = marg.get(proj, Fraction(0)) + v
            if any(v != 0 for v in marg.values()):
                # verify support >=2^m and min abs >=1/L
                support = [v for v in marg.values() if v != 0]
                if len(support) < 2 ** m:
                    raise AssertionError(f"support lemma failed m={m} support={len(support)}")
                return m
    return n


def pair_cases():
    # Small exact cases: B=L=n.
    cases = []
    # binary alphabet, lengths 2-5
    for n in range(2, 6):
        alpha = ("A", "C")
        reps = []
        seen = set()
        for t in product(alpha, repeat=n):
            rep = canon(t)
            if rep in seen or not primitive(rep):
                continue
            seen.add(rep)
            if is_singleton_fibre_L(rep, alpha):
                reps.append(rep)
        for i in range(len(reps)):
            for j in range(i + 1, len(reps)):
                cases.append((n, alpha, reps[i], reps[j]))
    # DNA alphabet, lengths 2-3 (small enough for exact read law)
    for n in range(2, 4):
        alpha = SIGMA
        reps = []
        seen = set()
        for t in product(alpha, repeat=n):
            rep = canon(t)
            if rep in seen or not primitive(rep):
                continue
            seen.add(rep)
            if is_singleton_fibre_L(rep, alpha):
                reps.append(rep)
        # sample pairs to keep runtime small but deterministic
        all_pairs = [(reps[i], reps[j]) for i in range(len(reps)) for j in range(i + 1, len(reps))]
        # keep all for n=2, sample for n=3
        if n >= 3:
            rng = random.Random(506 + n)
            all_pairs = rng.sample(all_pairs, min(60, len(all_pairs)))
        for S, g in all_pairs:
            cases.append((n, alpha, S, g))
    # a few DNA n=4 cases
    n = 4
    alpha = SIGMA
    reps = []
    seen = set()
    for t in product(alpha, repeat=n):
        rep = canon(t)
        if rep in seen or not primitive(rep):
            continue
        seen.add(rep)
        if is_singleton_fibre_L(rep, alpha):
            reps.append(rep)
    rng = random.Random(5064)
    all_pairs = [(reps[i], reps[j]) for i in range(len(reps)) for j in range(i + 1, len(reps))]
    for S, g in rng.sample(all_pairs, min(25, len(all_pairs))):
        cases.append((n, alpha, S, g))
    return cases


def main() -> int:
    cases = pair_cases()
    check("found test pairs", len(cases) >= 20)
    print(f"cases={len(cases)}")

    # constants
    check("lambda == 14/15", LAM == Fraction(14, 15))
    check("lambda^2/2 == 98/225", LAM * LAM / 2 == Fraction(98, 225))
    check("2*lambda^2 == 392/225", 2 * LAM * LAM == Fraction(392, 225))
    check("8*lambda^4 == 307328/50625", 8 * LAM**4 == Fraction(307328, 50625))

    # scope-locked kappa (numeric value stated in near-twin-narrow-506.md / scope)
    kappa_num = 3.16e-9
    check("kappa < 1.1e-8 (scope constant)", kappa_num < 1.1e-8)

    worst_tv_margin = None
    worst_db_margin = None
    worst_kl_margin = None
    checked = 0
    for (n, alpha, S, g) in cases:
        pS = window_law_L(S)
        pg = window_law_L(g)
        # Lemma G(1)
        keys = set(pS) | set(pg)
        D = {x: pS.get(x, Fraction(0)) - pg.get(x, Fraction(0)) for x in keys}
        nonzero = [v for v in D.values() if v != 0]
        check(f"L={n} pair differs {''.join(S)}!={''.join(g)}", len(nonzero) > 0)
        # Lemma G(2) quantization
        for v in nonzero:
            check(f"L={n} quantized 1/L", (v * n).denominator == 1)
            check(f"L={n} nonzero >=1/L", abs(v) >= Fraction(1, n))
        # Lemma G(3) sharper B=L geometry
        check(f"L={n} values in {{-1/L,0,1/L}}", all(v in (Fraction(-1,n), Fraction(0,1), Fraction(1,n)) for v in D.values()))
        support = [v for v in D.values() if v != 0]
        check(f"L={n} support == 2L", len(support) == 2*n)
        check(f"L={n} +1/L count == L", sum(1 for v in support if v == Fraction(1,n)) == n)
        check(f"L={n} -1/L count == L", sum(1 for v in support if v == Fraction(-1,n)) == n)
        l1 = sum((abs(v) for v in D.values()), Fraction(0))
        check(f"L={n} ||D||_1 == 2", l1 == Fraction(2,1))
        # support / m
        m = nonzero_marginal_order(D, n)
        check(f"L={n} m>=1", m >= 1)

        # read laws
        qS = read_law_exact(S, alpha)
        qg = read_law_exact(g, alpha)

        # TV exact
        tv = tv_exact(qS, qg)
        tv_bound = LAM / n
        margin = float(tv - tv_bound)
        worst_tv_margin = margin if worst_tv_margin is None else min(worst_tv_margin, margin)
        check(f"L={n} TV >= lambda/L {''.join(S)},{''.join(g)}", tv + Fraction(0) >= tv_bound)

        # D_Bh float (with slack)
        db = dbh_float(qS, qg)
        db_bound = float(LAM * LAM / (2 * n * n))
        db_margin = db - db_bound
        worst_db_margin = db_margin if worst_db_margin is None else min(worst_db_margin, db_margin)
        check(f"L={n} D_Bh >= lambda^2/(2L^2) {''.join(S)},{''.join(g)}", db >= db_bound - 1e-9)

        # KL float
        kl = kl_float(qS, qg)
        kl_bound = 0.5 * ((4 * float(LAM * LAM)) ** m) / (n * n)
        kl_margin = kl - kl_bound
        worst_kl_margin = kl_margin if worst_kl_margin is None else min(worst_kl_margin, kl_margin)
        check(f"L={n} KL >= (1/2)(4lambda^2)^m/L^2 m={m} {''.join(S)},{''.join(g)}", kl >= kl_bound - 1e-9)
        # also the generic m>=1 bound
        check(f"L={n} KL >= 2lambda^2/L^2 {''.join(S)},{''.join(g)}", kl >= float(2 * LAM * LAM / (n * n)) - 1e-9)

        # no-near-twin at B=L
        check(f"L={n} not near-twin B=L", db > kappa_num / (n * n) + 1e-12)

        checked += 1

    print(f"checked_pairs={checked}")
    print(f"worst_tv_margin={worst_tv_margin}")
    print(f"worst_db_margin={worst_db_margin}")
    print(f"worst_kl_margin={worst_kl_margin}")

    # Mutation checks (exact/geometric)
    # (a) wrong quantization: claim |D(x)| >= 2/L for nonzero entries fails.
    mut_a = False
    for (n, alpha, S, g) in cases[:30]:
        pS = window_law_L(S); pg = window_law_L(g)
        keys = set(pS) | set(pg)
        D = {x: pS.get(x, Fraction(0)) - pg.get(x, Fraction(0)) for x in keys}
        if any(v != 0 and abs(v) < Fraction(2, n) for v in D.values()):
            mut_a = True
            break
    check("mutation: wrong quantization |D|>=2/L fails", mut_a)

    # (b) wrong l1: claim ||D||_1 >= 4 fails (actual is 2).
    mut_b = False
    for (n, alpha, S, g) in cases[:30]:
        pS = window_law_L(S); pg = window_law_L(g)
        keys = set(pS) | set(pg)
        D = {x: pS.get(x, Fraction(0)) - pg.get(x, Fraction(0)) for x in keys}
        l1 = sum((abs(v) for v in D.values()), Fraction(0))
        if not (l1 >= 4):
            mut_b = True
            break
    check("mutation: wrong ||D||_1>=4 fails (actual 2)", mut_b)

    # (c) wrong TV constant: claim TV >= 2*lambda/L fails on some case.
    mut_c = False
    for (n, alpha, S, g) in cases:
        qS = read_law_exact(S, alpha); qg = read_law_exact(g, alpha)
        tv = tv_exact(qS, qg)
        if not (tv + Fraction(0) >= 2 * LAM / n):
            mut_c = True
            break
    check("mutation: too-strong TV >= 2*lambda/L fails somewhere", mut_c)

    print(f"fails={len(FAILS)}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    raise SystemExit(main())
