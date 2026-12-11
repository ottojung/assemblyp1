#!/usr/bin/env python3
"""Finite exact checks for the uniform 5% lower-bound assembly
(AssemblyP1/Noisy5LowerBoundAssembly.lean, issue #506 milestone 3,
lower-bound side).

Checks, with exact rational arithmetic (fractions.Fraction):

1. the adjacent-bound constant bookkeeping: `v5 = 45472/855`,
   `684 v5 = 181888/5`, and `1/52500 <= ln 2 / (684 v5)` given Mathlib's
   kernel-checked lower bound `0.6931471803 < ln 2`;
2. the algebraic identity used to factor the adjacent bound into the
   sample constant `1/52500` times the exact constant;
3. the shape of the closed form `NstarLB`: the `B^4` term is absent at
   `B = L`, present for `B > L`, and the maximum dominates both audited
   lower-bound components.

This is a finite arithmetic supplement; it does not check the general
lower-bound proofs, which are in Lean.

Run from the repository root:
    python3 docs/research/verify_506_noisy5_lower_bound_assembly.py
"""
from fractions import Fraction as F

checks = 0


def chk(cond, msg):
    global checks
    checks += 1
    assert cond, msg


V5 = F(45472, 855)
# The decimal lower bound on ln 2 proved in Mathlib (`Real.log_two_gt_d9`).
LOG2_LOWER = F(6931471803, 10 ** 10)
NSTAR_B = F(1, 52500)
NSTAR_EQ = F(1, 100000000)

# 1. Constant bookkeeping.
chk(684 * V5 == F(181888, 5), "684 * v5 = 181888/5")
chk(LOG2_LOWER > F(6929, 10000), "0.6931471803 > 0.6929")
chk(NSTAR_B <= LOG2_LOWER / (684 * V5), "1/52500 <= ln2/(684 v5)")
chk(NSTAR_B * 52500 == 1, "1/52500 * 52500 = 1")
chk(NSTAR_EQ * 100000000 == 1, "1e-8 * 1e8 = 1")

# 2. The algebra identity used in `hEq`: for every positive rational
# surrogate of log(1/delta), log 2, B and L,
#   (1/52500) B^4 (x/y) / L
#     = (B^4 x / (684 v5 L)) * ((684 v5) / (52500 y)).
xs = [F(1), F(3, 2), F(5), F(20, 3), F(6931471803, 10 ** 10)]
ys = [LOG2_LOWER, F(1), F(7, 10), F(3, 2)]
count = 0
for B in range(1, 9):
    for L in range(1, 7):
        for x in xs:
            for y in ys:
                left = NSTAR_B * F(B) ** 4 * (x / y) / F(L)
                right = (F(B) ** 4 * x / (684 * V5 * F(L))) * \
                    (684 * V5 / (52500 * y))
                chk(left == right, f"algebra identity B={B} L={L} x={x} y={y}")
                count += 1
chk(count == 8 * 6 * len(xs) * len(ys), "algebra grid size")


# 3. Shape of the closed form.
def nstar_lb(B, L, x, y, z):
    """Rational analogue: x = log(1/delta), y = log 2, z = log L."""
    bterm = NSTAR_B * F(B) ** 4 * (x / y) / F(L) if L < B else F(0)
    lterm = NSTAR_EQ * F(L) * (x / y + z)
    return max(bterm, lterm)


for L in range(2, 9):
    x, y, z = F(5), LOG2_LOWER, F(3, 2)
    chk(nstar_lb(L, L, x, y, z) == NSTAR_EQ * F(L) * (x / y + z),
        f"B = L: only the B = L term at L={L}")
    for B in range(L + 1, L + 6):
        val = nstar_lb(B, L, x, y, z)
        chk(NSTAR_B * F(B) ** 4 * (x / y) / F(L) <= val,
            f"B^4 term dominated at B={B} L={L}")
        chk(NSTAR_EQ * F(L) * (x / y + z) <= val,
            f"B = L term dominated at B={B} L={L}")

print(f"OK: {checks} checks passed")
