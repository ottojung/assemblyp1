#!/usr/bin/env python3
"""Independent finite checks for the review of the uniform 5% lower-bound
assembly (`AssemblyP1/Noisy5LowerBoundAssembly.lean`, issue #506 milestone 3).

These are finite exact-arithmetic supplements. They do not check the Lean
proofs; the general statements are the kernel-checked theorems.

Checks:

1. the component constants: `v5 = 45472/855`, `684 v5 = 181888/5`,
   `1/52500 <= ln 2/(684 v5)` given Mathlib's kernel-checked
   `0.6931471803 < ln 2`, and the exact reciprocal `684 v5/ln 2` bracketed
   in `(52480, 52482)` (so the note's "about 1/52480" is an approximation);
2. `t = log_2(1/delta) >= 3` on the stated domain `0 < delta <= 1/8`;
3. the algebraic identity
   `(1/52500) B^4 (x/y)/L = (B^4 x/(684 v5 L)) ((684 v5)/(52500 y))`
   on a rational grid;
4. the shape of the closed form: at `B = L` only the `B = L` term is
   present, at `B > L` the `B^4` term dominates (grid check with the
   conservative surrogate `z = L - 1 >= ln L`), and the form is
   nondecreasing in `B`;
5. the conversion step: for `y >= ln 2`, `(1/52500) x/y <= x/(684 v5)`.

Run from the repository root:
    python3 docs/research/verify_506_noisy5_lower_bound_assembly_review.py
"""
from fractions import Fraction as F

checks = 0


def chk(cond, msg):
    global checks
    checks += 1
    assert cond, msg


V5 = F(45472, 855)
# Mathlib `Real.log_two_gt_d9`: 0.6931471803 < log 2.
LOG2_LOWER = F(6931471803, 10 ** 10)
C_B = F(1, 52500)
C_EQ = F(1, 100000000)


def ln2_upper(terms=30):
    """Exact rational upper bound for ln 2 from ln 2 = 2 atanh(1/3).

    The partial sum `2 sum_{j<N} (1/3)^(2j+1)/(2j+1)` is a lower bound and
    the geometric tail is at most
    `2 (1/3)^(2N+1) / ((2N+1) (1 - 1/9))`.
    """
    x = F(1, 3)
    s = sum(2 * x ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return s + tail


# 1. Constants.
chk(684 * V5 == F(181888, 5), "684 * v5 = 181888/5")
chk(LOG2_LOWER < ln2_upper(), "0.6931471803 < ln 2 (kernel-checked lower bound)")
chk(C_B <= LOG2_LOWER / (684 * V5), "1/52500 <= 0.6931471803/(684 v5)")
chk((684 * V5) / ln2_upper() > 52480, "684 v5/ln 2 > 52480")
chk((684 * V5) / LOG2_LOWER < 52482, "684 v5/ln 2 < 52482")
chk(C_EQ * 100000000 == 1, "1e-8 * 1e8 = 1")

# 2. t >= 3 on the domain.
chk(F(1, 8) == F(1, 2 ** 3), "1/8 = 2^-3")
for d in [F(1, 8), F(1, 10), F(1, 100), F(1, 10 ** 6)]:
    chk(1 / d >= 8, f"delta = {d} implies t = log2(1/delta) >= 3")

# 3. The algebraic identity used to compare the exact adjacent constant
#    with the sample constant 1/52500.
xs = [F(1), F(3, 2), F(5), F(20, 3), F(1000)]
ys = [LOG2_LOWER, F(1), F(7, 10), F(3, 2)]
grid = 0
for B in range(1, 9):
    for L in range(1, 7):
        for x in xs:
            for y in ys:
                left = C_B * F(B) ** 4 * (x / y) / F(L)
                right = (F(B) ** 4 * x / (684 * V5 * F(L))) * \
                    (684 * V5 / (52500 * y))
                chk(left == right, f"identity B={B} L={L} x={x} y={y}")
                grid += 1
chk(grid == 8 * 6 * len(xs) * len(ys), "identity grid size")

# 4. Shape of the closed form.  `z = L - 1` is an upper bound for ln L,
#    so dominance checked with it is conservative.
def nstar_lb(B, L, x, y, z):
    bterm = C_B * F(B) ** 4 * (x / y) / F(L) if L < B else F(0)
    lterm = C_EQ * F(L) * (x / y + z)
    return max(bterm, lterm)


for L in range(2, 9):
    x, y, z = F(5), LOG2_LOWER, F(L - 1)
    chk(nstar_lb(L, L, x, y, z) == C_EQ * F(L) * (x / y + z),
        f"B = L: only the B = L term at L={L}")
    prev = nstar_lb(L, L, x, y, z)
    for B in range(L + 1, L + 6):
        val = nstar_lb(B, L, x, y, z)
        chk(val == C_B * F(B) ** 4 * (x / y) / F(L),
            f"B > L: B^4 term dominates at B={B} L={L}")
        chk(prev <= val, f"nondecreasing in B at B={B} L={L}")
        prev = val

# 5. Conversion: for y >= ln 2, (1/52500) x/y <= x/(684 v5).
for x in xs:
    for y in [LOG2_LOWER, F(1), F(3, 2)]:
        if y >= LOG2_LOWER:
            chk(C_B * x / y <= x / (684 * V5), f"conversion x={x} y={y}")

print(f"OK: {checks} checks passed")
