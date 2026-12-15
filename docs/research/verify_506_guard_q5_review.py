#!/usr/bin/env python3
"""Independent verification for the review of the guard-q5 Lean work
(docs/research/lean-506-guard-q5-review-506.md, #506 milestone 3,
epsilon = 1/20).

Everything is exact: fractions.Fraction and integers only, no floating point
in any decision.

[A] The composed accept constant of `PsiUc_accept_large_rotate_noQ`, exactly
    for u = 3..200 (the packet range; the Lean statement holds for all u):
        total = ((2^-(u+2) + 2^-(u+2) + 2^-(u+3) + 2^-(u+2)) + 2^-(u+2))
              = 4*2^-(u+2) + 2^-(u+3) = 9*2^-(u+3) = (9/8)*2^-u,
    and 2^-u < total < 2^-(u-1), so the accept bound is 1-total > 0.
    The same total is the note's displayed expression.
[B] The Qconj tail composed into [A]:  C(G,k) q^k <= 2^-(u+2) for u = 3..200
    with G = GQ u = 6u+25, k = G//2+1 = 3u+13, q = G/(49(u+2)).
[C] The `qGroup` partition facts (all Lean theorems over all n, G) checked
    exhaustively for n = 1..150 and G = 1..n:
        the groups partition {0,...,n-1}, are pairwise disjoint,
        |group j| = (j+1)*n//G - j*n//G, every group is nonempty,
        n <= 2*G*|group j|, and the sizes sum to n.
[D] Independence `avgP_mul_indep`: exhaustive for n = 0,1,2 over W = {0,1},
    all 0/1 functions f, g depending only on disjoint s, t, and a grid of pmfs;
    and the disjointness is necessary: n = 1, s = t = {0}, f = g = r_0,
    uniform p gives E[fg] = 1/2 but E f E g = 1/4.
[E] Non-vacuity of `PsiUc_accept_large_rotate_noQ` at the guard parameters
    L = 18, u = 3, n = 10^11 (the gate regime, the smallest legal L and u):
        ceilLog2 18 = 5, gate 10^7*18*(3+5+3) <= 10^11,
        2^28*18*(3+2+log 18) <= 10^11 and 2^29*18*(3+log 18) <= 10^11
        using the rigorous bound log 18 < 3 (partial exponential series),
        GQ 3 <= n, and the accept constant 1-9/64 = 55/64 > 0.
    Also the rotation/candidate data: g = S, d = 0 is a rotation of S, and
    S = A^17 C is primitive because it has no period H < 18 with H | 18
    (a single C), so `primitiveOk S = true`; Sconj := fun _ => True.
[F] The counting step of `card_qBad_of_not_Qconj`: for odd G, if at most
    G//2 groups are good for Qhat and good-for-A is a subset of good-for-Qhat,
    then at least G//2+1 groups are bad for A (checked for u = 3..100 and every
    possible count).
"""

from fractions import Fraction
from itertools import product
from math import comb

GQ = lambda u: 6 * u + 25


def check_composed_constant(u_values):
    tight = None
    for u in u_values:
        a = Fraction(1, 2 ** (u + 2))
        b = Fraction(1, 2 ** (u + 3))
        note = ((a + a + b + a) + a)
        assert note == 4 * a + b, u
        assert note == Fraction(9, 2 ** (u + 3)), u
        assert note == Fraction(9, 8) * Fraction(1, 2 ** u), u
        assert Fraction(1, 2 ** u) < note < Fraction(1, 2 ** (u - 1)), u
        assert 0 < 1 - note, u
        if tight is None or note > tight[1]:
            tight = (u, note)
    print(f"[A] composed constant = 9*2^-(u+3) = (9/8)*2^-u for "
          f"u = {u_values[0]}..{u_values[-1]}: OK")
    print(f"    largest total failure at u = {tight[0]}: {tight[1]} "
          f"(accept bound {1 - tight[1]})")


def check_qconj_tail(u_values):
    tightest = None
    for u in u_values:
        G = GQ(u)
        assert G % 2 == 1, u
        k = G // 2 + 1
        assert k == 3 * u + 13, u
        q = Fraction(G, 49 * (u + 2))
        lhs = comb(G, k) * q ** k
        rhs = Fraction(1, 2 ** (u + 2))
        assert lhs <= rhs, (u, lhs, rhs)
        margin = rhs / lhs
        if tightest is None or margin < tightest[1]:
            tightest = (u, margin)
    print(f"[B] C(G,k) q^k <= 2^-(u+2) for u = {u_values[0]}..{u_values[-1]}: OK")
    print(f"    tightest at u = {tightest[0]}, 2^-(u+2)/(C q^k) = "
          f"{float(tightest[1]):.6f}")


def check_qgroup(n_max=150):
    blocks = 0
    for n in range(1, n_max + 1):
        for G in range(1, n + 1):
            groups = [range(j * n // G, (j + 1) * n // G) for j in range(G)]
            flat = sorted(x for s in groups for x in s)
            assert flat == list(range(n)), (n, G)
            assert sum(len(s) for s in groups) == n, (n, G)
            for j, s in enumerate(groups):
                assert len(s) == (j + 1) * n // G - j * n // G, (n, G, j)
                assert 1 <= len(s), (n, G, j)
                assert n <= 2 * G * len(s), (n, G, j)
                blocks += 1
            for j in range(G):
                for j2 in range(j + 1, G):
                    assert set(groups[j]).isdisjoint(groups[j2]), (n, G, j, j2)
    print(f"[C] qGroup partition/card/pos/ge facts for n = 1..{n_max}, "
          f"G = 1..n: OK ({blocks} blocks)")


def avgP(p, f, n):
    total = Fraction(0)
    for r in product((0, 1), repeat=n):
        w = Fraction(1)
        for i in range(n):
            w *= p[i][r[i]]
        total += w * f(r)
    return total


def depends(f, s, n):
    seen = {}
    for r in product((0, 1), repeat=n):
        key = tuple(r[i] for i in s)
        if key in seen:
            if seen[key] != f(r):
                return False
        else:
            seen[key] = f(r)
    return True


def functions(n):
    dom = list(product((0, 1), repeat=n))
    for vals in product((0, 1), repeat=len(dom)):
        table = dict(zip(dom, vals))
        yield lambda r, table=table: Fraction(table[r])


def check_independence():
    pmfs = [{0: Fraction(1, 2), 1: Fraction(1, 2)},
            {0: Fraction(1, 3), 1: Fraction(2, 3)},
            {0: Fraction(2, 3), 1: Fraction(1, 3)}]
    instances = 0
    for n in (0, 1, 2):
        fs = list(functions(n))
        for choice in product(range(len(pmfs)), repeat=n):
            p = [pmfs[c] for c in choice]
            subsets = [set(range(n))] if n == 0 else [
                {i for i in range(n) if mask >> i & 1} for mask in range(2 ** n)]
            for s in subsets:
                for t in subsets:
                    if s & t:
                        continue
                    sfs = [f for f in fs if depends(f, s, n)]
                    tfs = [f for f in fs if depends(f, t, n)]
                    for f in sfs:
                        for g in tfs:
                            lhs = avgP(p, lambda r: f(r) * g(r), n)
                            rhs = avgP(p, f, n) * avgP(p, g, n)
                            assert lhs == rhs, (n, p, s, t)
                            instances += 1
    # disjointness is genuinely needed: s = t = {0}, f = g = r_0, uniform p.
    p = [{0: Fraction(1, 2), 1: Fraction(1, 2)}]
    f = lambda r: Fraction(r[0])
    assert avgP(p, lambda r: f(r) * f(r), 1) == Fraction(1, 2)
    assert avgP(p, f, 1) * avgP(p, f, 1) == Fraction(1, 4)
    print(f"[D] avgP_mul_indep for disjoint blocks: OK ({instances} instances)")
    print("    without disjointness (s = t = {0}): E[f*g] = 1/2 != 1/4 = E f E g")


def check_nonvacuous():
    L, u, n = 18, 3, 10 ** 11
    assert 2 ** 4 < L <= 2 ** 5  # ceilLog2 18 = 5
    ceil_log2 = 5
    gate = 10 ** 7 * L * (u + ceil_log2 + 3)
    assert gate <= n, gate
    # log 18 < 3, rigorously: the partial exponential series is below e^3.
    term = Fraction(1)
    partial = Fraction(0)
    for k in range(20):
        if k > 0:
            term *= Fraction(3, k)
        partial += term
    assert partial > 18, partial  # e^3 > 18, hence log 18 < 3
    log_bound = 3
    th28 = 2 ** 28 * L * (u + 2 + log_bound)
    th29 = 2 ** 29 * L * (u + log_bound)
    assert th28 <= n, (th28, n)
    assert th29 <= n, (th29, n)
    assert GQ(u) <= n
    assert 18 <= L and 2 <= n and 3 <= u
    accept = 1 - Fraction(9, 2 ** (u + 3))
    assert accept == Fraction(55, 64)
    # S = A^17 C is primitive: no period H < 18 dividing 18.
    S = [0] * 17 + [1]  # 0 = A, 1 = C
    for H in range(1, L):
        if L % H == 0:
            assert not all(S[i] == S[i % H] for i in range(L)), H
    print(f"[E] non-vacuity at L = {L}, u = {u}, n = {n}: gate {gate} <= n,")
    print(f"    2^28 threshold {th28} <= n, 2^29 threshold {th29} <= n,")
    print(f"    GQ u = {GQ(u)} <= n, accept constant {accept} > 0;")
    print("    g = S, d = 0 is a rotation; S = A^17 C primitive (single C)")


def check_bad_group_counting(u_values):
    checked = 0
    for u in u_values:
        G = GQ(u)
        assert G % 2 == 1
        k = G // 2 + 1
        for good_q in range(G + 1):
            for good_a in range(good_q + 1):
                bad_a = G - good_a
                if good_q < k:
                    assert k <= bad_a, (u, good_q, good_a)
                    checked += 1
    print(f"[F] not Qconj => at least G/2+1 bad groups for u = "
          f"{u_values[0]}..{u_values[-1]}: OK ({checked} cases)")


def main():
    u_values = list(range(3, 201))
    check_composed_constant(u_values)
    check_qconj_tail(u_values)
    check_qgroup()
    check_independence()
    check_nonvacuous()
    check_bad_group_counting(list(range(3, 101)))
    print("all exact checks passed")


if __name__ == "__main__":
    main()
