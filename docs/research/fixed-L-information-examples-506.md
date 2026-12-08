# Exact fixed-L information examples and singular asymptotics at L=2

Issue #506, 2026-12-08 UTC. Analytical consequences and exact finite
calculations for fixed-L-exact-minimax-506.md. Not a uniform-in-L
claim or a completed independent audit.

For any L>=2 and positive-entry informative substitution channel,
the one-defect ray of A^(g-1)C has k the single all-A L-mer.
The invariant wK is \(-K_A^{\otimes L}\sum_{j=1}^L Z_j\),
where Z_j=K_C(Y_j)/K_A(Y_j)-1. The Z_j are independent
centered under the all-A noisy product law. Hence its value is
exactly
\[
 I_{\rm one}=L\lambda^2(1/(1-\varepsilon)+3/\varepsilon),
 \quad\lambda=1-4\varepsilon/3.
\]
This bounds I_{L,epsilon} above, but need not minimize it.

For L=2, the ray of two equal runs A^m C^m, m>=3, with
k_AA=k_CC=1, has Delta=2, and
w_AA=w_CC=2, w_AC=w_CA=-2, other entries zero.
The support graph has two heavy loops and two connecting light
arcs, so it is a valid primitive singleton (by the compressed
criterion or direct spelling). Put a=1-epsilon, p=epsilon/3.
Its noisy limiting mixture is u=(K_A tensor K_A+K_C tensor K_C)/2
(tensor products). Since the row and column sums of w vanish,
wK=lambda² w. Its value is
\[
 I_{\rm two}
 =8\lambda^4\left(\frac{2}{a^2+p^2}+\frac1{ap}\right).
 \tag{1}
\]
Thus near the singular rate 3/4 the hardest fixed-length ray
need not be the one-defect family.

## Exact leading singular behavior

We prove, as epsilon->3/4 through informative rates,
\[
 I_{2,\varepsilon}\sim 256\lambda^4.
\]
In fact the two-run ray is a minimizer for all sufficiently
small nonzero |lambda|.

For any ray, w is an integer balanced 4-by-4 matrix of total
sum zero. If a row sum is a nonzero integer, its noisy marginal
is lambda times that row sum. Cauchy-Schwarz on the corresponding
row gives I>=lambda² (sum of u over that row <=1). Therefore
for sufficiently small |lambda| a minimizing ray must have
all row sums zero, by the O(lambda^4) upper (1). Balance makes
column sums zero as well. Then wK=lambda²w exactly.

Every ray has a count-one unchanged coordinate equal to -Delta
in w. If Delta=1, k is one self-loop, and vanishing row sums
would require the clean genome to consist of only that one
letter, incompatible with primitive length>=2. If Delta=2
and k primitive, it is either two distinct self-loops or one
directed two-cycle (a nonprimitive k of weight two on one
loop can always be divided, reducing I).
For a two-cycle AC,CA, vanishing row sums would force the
genome to use only A,C in equal proportions. Balance forces
c_AC=c_CA. A heavy cycle needs exactly one noncycle exit,
so at most one of AA,CC is positive; at least one must be
positive for primitivity. Then the two row sums of c differ,
contradiction. For two loops AA,CC, vanishing row sums
requires only A,C with equal totals. Strong connectivity
and the heavy-degree restriction force c_AC=c_CA=1;
hence the diagonal counts are equal and w is exactly the
two-run matrix above, up to relabeling. Its squared Frobenius
norm is 16.

For Delta>=3, choose an entry -Delta. The remaining entries
in its row sum to Delta, those in its column sum to Delta,
and the block outside both sums to -Delta. These three
disjoint groups of integer entries each contribute squared
norm at least Delta (sum of squares >= sum of absolute
values >= absolute sum). Thus ||w||²>=Delta²+3Delta>=18.

All entries of u approach 1/16 uniformly in the ray as
epsilon->3/4, since u is any convex mixture of the finitely
many channel rows at L=2. Thus among zero-row-sum rays
I/lambda⁴ is bounded below by (16-o(1))||w||², uniformly.
The gap between 16 and 18 excludes Delta>=3 for sufficiently
small |lambda|, and the Delta=2 classification proves the
minimizer assertion and singular limit. This is a
fixed-L endpoint limit; no interchange with growing L or B
is asserted. In particular the noisy exact minimax sample
constant in the B->infinity limit has a lambda^-4 rather
than lambda^-2 divergence at L=2.

## Exact finite verification

The companion script verify_506_fixed_L_exact_minimax.py
checks the ray information and Hellinger limit for one-defect
rays at L=2..5 and two noise rates, and the eligible exclusion
ray with L=2 (I=17/2, not claimed minimal).
Its bounded census checked 7,442 cycle increments at binary
lengths through 14 and DNA lengths through 7, including
Delta² M>=L and the strengthened single-cycle gap bound.
In that census every ray at L<=7 had a distinguishing
marginal of order at most two; this is NOT a general theorem.

The --l2 mode enumerates every possible support of a valid
branch-compressed L=2 singleton graph up to alphabet
permutations, then uses the finite representative bound
from the minimax theorem and the loop-arc parameterization
to search all primitive ray increments with value <=the
reference upper. The 47 support configurations include
separate choices when a sole branching vertex has two
self-loop arcs (at most one may be repeated). For each
configuration the base uses all compressed arcs once.
All valid counts arise by repeating self-loop arcs, with
nonloop arc counts one. The search requires changed arc
multiplicities >=2 and normalizes by subtracting laps
until some changed arc has extra count <=its increment.
Because the base length is >=2 this is the finite bound
representative for L=2; it suffices to search lengths <=3R,
where R is the integer inverse-norm bound computed in the
script. Alphabet symmetry preserves the substitution law
and objective.

The exact rational results are:
- epsilon=1/4: R=11, 10,757 bounded representatives checked,
  I_{2,1/4}=320/27, attained by the one-defect ray;
- epsilon=1/2: R=22, 360,418 bounded representatives checked,
  I_{2,1/2}=16/9, also attained by the one-defect ray.
These are exhaustive calculations conditional on the
proved graph characterization and representative bound,
not kernel-checked results. No floating approximation is
used in either minimization. The script's decimal
Hellinger-limit checks are separate numerical sanity tests.


The additional exact search at epsilon=3/5 completed: R=27,
989,273 bounded representatives were checked, and the minimum
was 36/125, attained by AAACCC with increment AA+CC. This
establishes the two-run transition in the finite optimization
at this rate, conditional on the analytical reduction.
