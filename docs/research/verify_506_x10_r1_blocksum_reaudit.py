#!/usr/bin/env python3
"""Independent re-audit checker for the repaired BLOCK-SUM note (#506 milestone 2).

This script re-checks, from the definitions and with exact integer /
Fraction arithmetic, the four items of the focused re-audit packet:

  [A] Theorem EQUIV-BLOCK, forward direction: the spaced encoding consumed
      through block sums only (isolation claim of x10-r1-blocksum-506.md 2.1).
  [B] Theorem EQUIV-BLOCK, reverse direction: profile split and class sums
      from the cyclic profile (2.2).
  [C] Lemma QS in its repaired (R-QS) form: deterministic decision trees
      enumerated exactly, the worst-case-query bound for randomized
      algorithms checked per seed on every small tree, and the
      random-permutation-search counterexample to the refuted
      expected-query form.
  [D] Lemma IM in its repaired (R-IM) form: the 2q+1 atom bound for fixed
      interval sets, exhaustive minimality of q = ceil((M-1)/2) for small
      M, and the adaptive binary-search remark ceil(log2 M).
  [T] the repaired statements are the only QS/IM forms cited in the note.

Standard library only; exact integers and Fractions; no randomness; no
floating point in any decision.  Written independently of
verify_506_x10_r1_blocksum.py and verify_506_x10_r1_blocksum_audit.py.
"""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from pathlib import Path

COUNTS: dict[str, int] = {}


def check(section: str, condition: bool, message: str = "") -> None:
    COUNTS[section] = COUNTS.get(section, 0) + 1
    if not condition:
        raise AssertionError(f"[{section}] {message or 'check failed'}")


# --------------------------------------------------------------------------
# shared definitions (from the note 1.2 and the branch note)
# --------------------------------------------------------------------------


def smallest_even_gt(b: int) -> int:
    s = b + 1
    return s if s % 2 == 0 else s + 1


def balanced_partition(lags: list[int], b: int, extra_at_end: bool) -> list[list[int]]:
    """Balanced consecutive partition of ``lags`` into classes of size <= b."""
    n = len(lags)
    if n == 0:
        return []
    m = (n + b - 1) // b
    if m == 1:
        sizes = [n]
    else:
        q, r = divmod(n, m)
        if extra_at_end:
            sizes = [q] * (m - r) + [q + 1] * r
        else:
            sizes = [q + 1] * r + [q] * (m - r)
    classes = []
    start = 0
    for size in sizes:
        classes.append(lags[start : start + size])
        start += size
    return classes


# --------------------------------------------------------------------------
# [A] EQUIV-BLOCK forward: spaced encoding consumed through block sums
# --------------------------------------------------------------------------


def check_forward(L: int, b: int, p: list[int], q: list[int], extra_at_end: bool) -> None:
    S = smallest_even_gt(b)
    beta = S * L + S + 2
    lam = beta + 2 * S * L + b + 16  # L1 = 0
    u = [0] * lam
    for i in range(L):
        u[S * i] = p[i]
        u[S * i + 1] = 1
    for j in range(L):
        u[beta + S * j] = q[j]
    v = [u[t] * u[(t + 1) % lam] for t in range(lam)]

    def F(a: int) -> int:
        return sum(v[t] * u[(t + 1 + a) % lam] for t in range(lam))

    A = [a for a in range(lam) if a not in (0, lam - 1)]
    classes = balanced_partition(A, b, extra_at_end)
    class_of: dict[int, int] = {}
    for index, cls in enumerate(classes):
        for a in cls:
            class_of[a] = index
    targets = [beta - 1 + S * k for k in range(L)]
    c = [sum(p[i] * q[i + k] for i in range(L - k)) for k in range(L)]
    seen: set[int] = set()
    for k, a_k in enumerate(targets):
        check("A", a_k in class_of, "target lag outside A_1")
        index = class_of[a_k]
        check("A", index not in seen, "two targets in one class")
        seen.add(index)
        cls = classes[index]
        check("A", sum(F(x) for x in cls) == c[k], "class sum is not c_k")
        for x in cls:
            if x != a_k:
                check("A", F(x) == 0, "non-target lag of the class does not vanish")


def run_A() -> None:
    patterns = {
        5: [([1, 0, 1, 0, 0], [0, 1, 0, 1, 1]), ([1, 1, 0, 0, 1], [1, 0, 0, 1, 0])],
        6: [([1, 0, 0, 1, 0, 1], [0, 1, 1, 0, 1, 0]), ([1, 1, 1, 0, 0, 0], [0, 0, 1, 1, 0, 1])],
    }
    for L in range(2, 5):  # exhaustive p, q
        for p_bits in range(1 << L):
            p = [(p_bits >> i) & 1 for i in range(L)]
            for q_bits in range(1 << L):
                q = [(q_bits >> i) & 1 for i in range(L)]
                for b in range(1, 5):
                    for placement in (True, False):
                        check_forward(L, b, p, q, placement)
    for L, cases in patterns.items():  # patterned larger L
        for p, q in cases:
            for b in range(1, 5):
                for placement in (True, False):
                    check_forward(L, b, p, q, placement)


# --------------------------------------------------------------------------
# [B] EQUIV-BLOCK reverse: profile split and class sums from R
# --------------------------------------------------------------------------


def run_B() -> None:
    for L in range(2, 7):
        for u_bits in range(1 << L):
            u = [(u_bits >> i) & 1 for i in range(L)]
            for x in range(1, min(3, L - 1) + 1):
                v = [u[t] * u[(t + x) % L] for t in range(L)]
                R = [sum(v[t] * u[(t + s) % L] for t in range(L)) for s in range(L)]

                def lin(a: list[int], c: list[int], k: int) -> int:
                    return sum(a[i] * c[i + k] for i in range(L - k)) if k < L else 0

                for s in range(L):
                    rhs = lin(v, u, s) + (lin(u, v, L - s) if s > 0 else 0)
                    check("B", R[s] == rhs, "profile split identity")
                A = [a for a in range(L) if a not in (0, (-x) % L)]
                for b in range(1, 4):
                    for placement in (True, False):
                        for cls in balanced_partition(A, b, placement):
                            direct = sum(
                                sum(v[t] * u[(t + x + a) % L] for t in range(L))
                                for a in cls
                            )
                            from_R = sum(R[(x + a) % L] for a in cls)
                            check("B", direct == from_R, "class sum from R")


# --------------------------------------------------------------------------
# [C] Lemma QS (R-QS): decision trees, worst-case bound, permutation search
# --------------------------------------------------------------------------


def all_trees(M: int):
    """Enumerate every deterministic equality-query decision tree for M classes.

    A tree over a candidate set S and unqueried set U either stops with an
    output in S, or queries some J in U and recurses on the yes branch
    (candidates {J}) and the no branch (candidates S \\ {J}).
    Yields (worst_case_queries, correct_set, background_query_set).
    """

    def rec(S: frozenset[int], U: frozenset[int]):
        # stop: output any candidate (correct only when the candidate is unique)
        for out in S:
            yield (0, frozenset({out}) if S == frozenset({out}) else frozenset(), frozenset())
        # query J: the yes branch is reachable only when J is still a candidate
        for J in U:
            for yes_depth, yes_correct, _ in rec(frozenset({J}), U - {J}):
                for no_depth, no_correct, no_bg in rec(S - {J}, U - {J}):
                    reachable = J in S
                    yield (
                        max(1 + yes_depth, 1 + no_depth) if reachable else 1 + no_depth,
                        no_correct | (yes_correct if reachable else frozenset()),
                        frozenset({J}) | no_bg,
                    )

    yield from rec(frozenset(range(M)), frozenset(range(M)))


def run_C() -> None:
    # (i) exhaustive enumeration of deterministic trees for M <= 4:
    #     every correct tree has worst-case depth >= M-1, and the per-seed
    #     bound |correct| <= |Q_bg| + 1 holds for every tree.
    for M in range(1, 5):
        best_correct = None
        count_correct = 0
        for worst, correct, q_bg in all_trees(M):
            check("C", len(correct) <= len(q_bg) + 1, "per-seed all-background bound")
            if len(correct) == M:
                count_correct += 1
                check("C", worst >= M - 1, "correct tree below M-1 worst-case queries")
                best_correct = worst if best_correct is None else min(best_correct, worst)
        check("C", count_correct > 0, "no correct tree")
        check("C", best_correct == M - 1, "minimum worst-case depth is not M-1")
    # (ii) the exact minimum via the recurrence best(S) = |S|-1
    for M in range(1, 9):
        memo = {frozenset([j]): 0 for j in range(M)}
        for size in range(2, M + 1):
            for S in map(frozenset, __import__("itertools").combinations(range(M), size)):
                memo[S] = 1 + min(memo[S - {J}] for J in S)
        check("C", memo[frozenset(range(M))] == M - 1, "recurrence minimum")
    # (iii) repaired randomized bound: M(1-delta) <= q+1 implies q >= (1-delta)M-1
    for M in range(1, 13):
        for delta in (Fraction(0), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2),
                      Fraction(3, 4), Fraction(7, 8), Fraction(1)):
            bound = (1 - delta) * M - 1
            for q in range(0, M + 1):
                if Fraction(q) < bound:
                    check("C", M * (1 - delta) > q + 1, "repaired bound algebra")
    # (iv) random-permutation search: expected (M+1)/2 queries at delta = 0
    for M in range(1, 8):
        total = 0
        for a0 in range(M):
            acc = 0
            for perm in permutations(range(M)):
                acc += perm.index(a0) + 1
            check("C", Fraction(acc, math.factorial(M)) == Fraction(M + 1, 2),
                  "permutation-search expectation")
            total += acc
        check("C", total == M * math.factorial(M) * (M + 1) // 2, "aggregate expectation")
        # (M+1)/2 < M-1  <=>  M >= 4: exactly when the expected form is refuted
        check("C", (Fraction(M + 1, 2) < M - 1) == (M >= 4), "counterexample range")


# --------------------------------------------------------------------------
# [D] Lemma IM (R-IM): atoms for fixed interval sets, separation, binary search
# --------------------------------------------------------------------------


def atoms(M: int, intervals: tuple[tuple[int, int], ...]) -> int:
    patterns = set()
    for p in range(M):
        patterns.add(tuple(k for k, (i, j) in enumerate(intervals) if i <= p < j))
    return len(patterns)


def separates(M: int, intervals: tuple[tuple[int, int], ...]) -> bool:
    return atoms(M, intervals) == M


def run_D() -> None:
    # (i) the 2q+1 atom bound for fixed interval sets (exhaustive small cases)
    for M in range(1, 9):
        for q in range(0, 4):
            if q == 0:
                check("D", atoms(M, ()) <= 1, "zero intervals")
                continue
            best = 0
            for intervals in combinations_with_replacement(
                [(i, j) for i in range(M) for j in range(i + 1, M + 1)], q
            ):
                n_atoms = atoms(M, intervals)
                check("D", n_atoms <= 2 * q + 1, "atom bound 2q+1")
                check("D", n_atoms <= M, "atom bound M")
                best = max(best, n_atoms)
            check("D", best == min(M, 2 * q), "realized maximum is min(M, 2q)")
    # (ii) the atom count is necessary: no separating set with 2q+1 < M
    for M in range(2, 10):
        pool = [(i, j) for i in range(M) for j in range(i + 1, M + 1)]
        for q in range(0, M):
            if 2 * q + 1 >= M:
                break
            for intervals in combinations_with_replacement(pool, q):
                check("D", not separates(M, intervals), "separation below the atom bound")
    # (iii) the lemma's arithmetic form: min{q : 2q+1 >= M} = ceil((M-1)/2)
    for M in range(1, 1001):
        qmin = next(q for q in range(M + 1) if 2 * q + 1 >= M)
        check("D", qmin == (M - 1 + 1) // 2, "min q = ceil((M-1)/2)")
    # (iv) exact minimal q for separation, exhaustive for M <= 8 (sharper: ceil(M/2))
    for M in range(2, 9):
        pool = [(i, j) for i in range(M) for j in range(i + 1, M + 1)]
        exact = None
        for q in range(0, M):
            if any(separates(M, intervals)
                   for intervals in combinations_with_replacement(pool, q)):
                exact = q
                break
        check("D", exact is not None, "separation impossible")
        check("D", exact == (M + 1) // 2, "exact minimum is ceil(M/2)")
        check("D", exact >= (M - 1 + 1) // 2, "lemma lower bound holds")
    # (iii) adaptive binary search uses ceil(log2 M) idealized measurements
    for M in range(1, 1025):
        worst = 0
        for a0 in range(M):
            lo, hi, used = 0, M, 0
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if lo <= a0 < mid:
                    hi = mid
                else:
                    lo = mid
                used += 1
            check("D", lo == a0 and hi == a0 + 1, "binary search identifies a0")
            worst = max(worst, used)
        check("D", worst == math.ceil(math.log2(M)) if M > 1 else worst == 0,
              "binary search worst case is ceil(log2 M)")


# --------------------------------------------------------------------------
# [T] the repaired forms are the only QS/IM forms cited in the note
# --------------------------------------------------------------------------


def run_T() -> None:
    here = Path(__file__).resolve().parent

    def flat(name: str) -> str:
        return " ".join((here / name).read_text(encoding="utf-8").split())

    note, audit, gap = (flat("x10-r1-blocksum-506.md"),
                        flat("x10-r1-blocksum-audit-506.md"),
                        flat("m2-gap-map-506.md"))
    check("T", "expected-count form is false" in note, "refutation not recorded")
    check("T", "expected number of queries" not in note, "refuted expectation form survives")
    check("T", "q >= (1-delta)M - 1" in note, "repaired QS bound missing")
    check("T", "non-adaptive" in note, "non-adaptive IM qualifier missing")
    check("T", "R-QS" in audit and "R-IM" in audit, "audit repairs not recorded")
    check("T", "non-adaptive interval measurements" in gap,
          "gap map does not cite the non-adaptive IM form")


def main() -> int:
    run_A()
    run_B()
    run_C()
    run_D()
    run_T()
    total = sum(COUNTS.values())
    print("re-audit checker: all checks pass")
    for section in sorted(COUNTS):
        print(f"  [{section}] {COUNTS[section]} exact checks")
    print(f"  total {total} exact checks")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
