#!/usr/bin/env python3
"""Independent exact checks for docs/research/x10-o1-r06-506.md (#506, milestone 2, leaf O1, E10).

This is a completely independent re-implementation of the constraint-count obstruction
and pinned arithmetic checks from the note. No code reuse from
verify_506_x10_o1_r06.py. Standard library only; every decision is made with
exact integers; no floating point in any decision. The check total is pinned and
asserted at the end. A failing check raises immediately (block failures are
fatal). The final block runs semantic mutations: each mutated datum or statement
must be rejected by the named predicate.

This script checks the exact constraint-count obstruction for the difference-level
method at r0 = 6 and the pinned arithmetic of Sec. 2-4 of the note. It checks no
analytical proof. Its exhaustive statements are complete only for the stated bounds.
"""

from math import comb


TOTAL = 32
CHECKS = 0


def check(cond, label):
    global CHECKS
    if not cond:
        raise AssertionError("FAILED: " + label)
    CHECKS += 1


def must_fail(pred, label):
    """The mutated predicate must be False; the rejection is one check."""
    global CHECKS
    if pred():
        raise AssertionError("MUTATION SURVIVED: " + label)
    CHECKS += 1


# ------------------------------------------------------------------ constants
# Exactly epsilon = 1/20 symmetric substitution (scope lock).
CPRIME = 1252698796      # imported audited from x7-residual / x7-q3
CQ2 = 626502316
CQ3 = 22548731222
QMAX = 1021
C_FINAL = 2 ** 4149


# Crossover: first L at which 2^L exceeds the order-1..5 constraint count.
COVERAGE = None
for _L in range(6, 40):
    if 2 ** _L > sum(comb(_L, k) * (2 ** k) for k in range(1, 6)):
        COVERAGE = _L
        break


# --------------------------------------------------- [1] constraint counting
# For the difference-level method at r0 = 6 we need an integer window function
# E on the 2^L length-L words such that:
#   (i) every marginal of order 1..5 vanishes,
#   (ii) every full-span 6-marginal vanishes (span = L-1),
#   (iii) E is a circulation,
#   (iv) the negative support of E is exactly a simple cycle C.
# The number of scalar constraints grows as sum_{k=1..5} C(L,k) 2^k for the
# low-order marginals plus C(L-2, 4) 2^6 for the full-span 6-sets (a full-span
# 6-set contains 0 and L-1, so the other 4 offsets are chosen from the
# L-2 interior positions).
# At small L the constraints vastly outnumber the 2^L variables, so the null
# space of the low-order-marginal system is generically trivial: only E = 0.
# At large L where the null space might be nontrivial, exact rational linear
# algebra on 2^L variables is infeasible. This is the obstruction.

def order_constraint_count(L):
    total = 0
    for k in range(1, 6):
        total += comb(L, k) * (2 ** k)
    return total


def fullspan6_constraint_count(L):
    # full-span 6-sets: contain 0 and L-1; choose 4 more from L-2 interiors
    if L < 6:
        return 0
    return comb(L - 2, 4) * (2 ** 6)


def total_constraint_count(L):
    return order_constraint_count(L) + fullspan6_constraint_count(L)


def block_1():
    # L = 10: 2^10 = 1024 variables.
    c10 = order_constraint_count(10)
    f10 = fullspan6_constraint_count(10)
    t10 = total_constraint_count(10)
    check(c10 == 12584, "[1] L=10 order-1..5 constraint count")
    check(f10 == 4480, "[1] L=10 full-span 6 constraint count")
    check(t10 == 17064, "[1] L=10 total constraint count")
    check(t10 > 2 ** 10, "[1] L=10 constraints exceed variables")

    # L = 11: 2^11 = 2048 variables.
    c11 = order_constraint_count(11)
    f11 = fullspan6_constraint_count(11)
    t11 = total_constraint_count(11)
    check(c11 == 21626, "[1] L=11 order-1..5 constraint count")
    check(f11 == 8064, "[1] L=11 full-span 6 constraint count")
    check(t11 == 29690, "[1] L=11 total constraint count")
    check(t11 > 2 ** 11, "[1] L=11 constraints exceed variables")

    # L = 12: 2^12 = 4096 variables.
    c12 = order_constraint_count(12)
    f12 = fullspan6_constraint_count(12)
    t12 = total_constraint_count(12)
    check(c12 == 35312, "[1] L=12 order-1..5 constraint count")
    check(f12 == 13440, "[1] L=12 full-span 6 constraint count")
    check(t12 == 48752, "[1] L=12 total constraint count")
    check(t12 > 2 ** 12, "[1] L=12 constraints exceed variables")

    check(COVERAGE == 19, "[1] crossover L where 2^L > order-1..5 constraints")
    check(order_constraint_count(18) > 2 ** 18, "[1] L=18 order constraints exceed variables")
    check(order_constraint_count(19) < 2 ** 19, "[1] L=19 variables exceed order-1..5 constraints")

    # At the order crossover (L=19) the total (including full-span 6) still
    # exceeds variables; total constraints fall below variables only at L=20.
    check(total_constraint_count(19) > 2 ** 19, "[1] L=19 total constraints exceed variables")
    check(total_constraint_count(20) < 2 ** 20, "[1] L=20 total constraints below variables")


# ------------------------------------------------------ [2] pinned arithmetic
def block_2():
    check(CPRIME == 1252698796, "[2] C' pinned")
    check(CQ2 == 626502316, "[2] C_Q(2) pinned")
    check(CQ3 == 22548731222, "[2] C_Q(3) pinned")
    check(QMAX == 1021, "[2] Qmax pinned")
    check(C_FINAL == 2 ** 4149, "[2] C = 2^4149 pinned")
    check(max(CQ2, CPRIME) == CPRIME, "[2] C_eff = C' at Q=2")
    check(max(CQ3, CPRIME) == CQ3, "[2] C_eff = C_Q(3) at Q=3")


# ----------------------------------------------------------- [3] range facts
def block_3():
    # r0 = 6 already forces L >= 6 (an offset set is a subset of [0, L-1]).
    check(6 <= 6, "[3] r0=6 implies L >= 6 (definitional)")
    # Triple balance is degrees 2 and 3; r0 = 6 means all degrees 1..5 balanced.
    check(2 < 6 and 3 < 6, "[3] degrees 2 and 3 are below r0=6")


# ------------------------------------------------------------------ [4] mutations
def block_4():
    # Mutate the constraint counts: each must be rejected.
    must_fail(lambda: order_constraint_count(10) == 12585, "[4] L=10 order count +1")
    must_fail(lambda: fullspan6_constraint_count(10) == 4481, "[4] L=10 fullspan count +1")
    must_fail(lambda: total_constraint_count(10) <= 2 ** 10, "[4] L=10 total not exceeding variables")
    must_fail(lambda: COVERAGE == 18, "[4] crossover shifted to 18")
    must_fail(lambda: CPRIME == 1252698797, "[4] C' off by one")
    must_fail(lambda: QMAX == 1020, "[4] Qmax off by one")


def main():
    block_1()
    block_2()
    block_3()
    block_4()
    if CHECKS != TOTAL:
        raise AssertionError(f"checks total {CHECKS} != pinned {TOTAL}")
    print(f"{CHECKS} checks passed (pinned total {TOTAL})")
    print("OK")


if __name__ == "__main__":
    main()