# Projected likelihood distances for the dense 5% estimator (#506)

Status: analytical result, independently audited at `9dcdd1f`
(2026-12-11: PASS for the new projected-distance claims, conditional on
the audited #550 and #551 results). This
extension uses the rounded-chain construction from [PR #550][550] and
the comparable-law likelihood prefix from [PR #551][551]. It changes
the work needed for the pair-distance certificate. It is a partial
result for the dense regime of milestone 2.

## 1. Statement

Use the [controlling benchmark](joint-input-linear-goal-506.md) at exactly
5% substitutions. Let `h` be the true length, `D=4^L`, `V=3307/3136`, and
`K=ceil(L sqrt(V^L))` as in
[the dense-prefix candidate](dense-certified-prefix-506.md). Replace its
dense conditions by

    h>=64K,      h^4>=D K L.                                (A)

Then a randomized length-blind estimator has worst-case bounded-word
runtime `O(nL+L)` and maximum rotation error at most `2^-t` on truths
satisfying (A), whenever `B>L`, `t>=3`, and
`n>=C N*(B,L,1/20,2^-t)` for an absolute constant `C`. We count each
independent random bit as one word-RAM operation. In #551 the second
condition is `h^4>=D K^2`; (A) saves the factor `K/L` in that threshold.
The sample comparison still uses the unrestricted benchmark over all
truths through `B`. No noisy endpoint or Lean formalization follows.

Keep the training and candidate chain of #551. Conditional on good
training, it supplies `M<=5K` positive noisy candidate laws `q_i` in
length order. Candidate laws are pairwise pointwise comparable with
ratios in `[1/4,4]`, and candidates through `B` are primitive singleton
truths in the minimax class. For the latter, anchor each varying
heavy cycle at its unique alternative outgoing edge at the branching
vertex. That edge has count one and may point back to the cycle. In the
Euler ordering, after taking that edge, the first subsequent arrival
at the branching vertex is followed by all full laps of the heavy cycle,
since the ordering cannot use the anchor edge again. Adding or removing
laps there is a bijection on the anchored orderings. This is the lap
closure used by #551. In particular its proof applies to chords and
self-loop anchors as well as edges leaving the cycle vertex set.

The dense-training allocation guard `D<=n/4` and the coarse Bernstein
guard remain automatic at the sufficient sample size: `U>=h`,
`nL>=C0 U^4 t`, and `h^4>=D K L>=D L^2`. All coarse work and the
holdout scores remain as in #551.

## 2. Common weighted distances

With candidate `q_1` as a reference set

    x_i(y)=q_i(y)/sqrt(q_1(y)),
    d_ij=||x_i-x_j||_2^2.

Pointwise comparability gives both

    KL(q_j||q_i) <= 4 d_ij,
    H^2(q_i,q_j)=1-rho(q_i,q_j) >= d_ij/72.                (1)

For the second inequality use `(sqrt(r)-1)^2=(r-1)^2/(sqrt(r)+1)^2`
with `r=q_j(y)/q_i(y)<=4`, so `H^2` bounds one eighteenth of
chi-square relative to `q_i` from below. Since `q_i<=4 q_1`, that
chi-square is at least `d_ij/4`.

Suppose the initial prefix of candidates through `B` has an unrestricted
reconstructor of error at most `2^-t` from `s=N*(B,L,1/20,2^-t)` reads.
For `j` at rank `r` among alternatives to `i` ordered by the increasing
`d_ij` in this prefix, the binary and local Fano arguments of #551,
now using `KL<=4d`, give

    s d_ij >= (t+log2(r+1))/64.                            (2)

This certifies the prefix through `B` without knowing its endpoint.

## 3. Dyadic random projection

Use `m` holdout observations. Choose `a` with `2^a>=10^4 m D`
and take each coordinate of `x_i` rounded down to the `2^-a` mesh,
obtaining `v_i`. The coordinate lies in `[0,4]` by comparability.
Binary searching the integer numerator `z` of the rounded coordinate
uses the exact comparison `z^2 q_1(y)<=2^(2a) q_i(y)^2`. Each
candidate requires `O(D log(n+2))` work and only bounded words, since
`D<=n/4` and the integer channel numerators have `O(log U+L)` bits.
The true `||x_i||_2^2<=4`. The rounding error of a single vector is
at most `sqrt(D) 2^-a<=1/(10^4 m)`. Therefore, for every pair,

    | ||v_i-v_j||_2^2 - d_ij | <= epsilon,  epsilon=1/(100m).

Generate `k` independent sign rows, each with `D` independent fair
signs. Compute each row's dot product with all `v_i`. For a sufficiently
large absolute constant and `k=ceil(C1(t+log2(2M+2)+10))`, the
[Rademacher Johnson–Lindenstrauss bound][jl] and union bound give,
with conditional projection failure at most `2^(-t-4)`, the following
simultaneously for all pairs of the fixed rounded vectors. If
`w_i` is the vector of the `k` dot products and
`dtilde_ij=||w_i-w_j||_2^2/k`, then

    (d_ij-epsilon)/2 <= dtilde_ij <= 3(d_ij+epsilon)/2.

Take `dlow_ij=max(0,dtilde_ij/2-epsilon)` and
`e_ij=floor(m dlow_ij/72)`. On the projection event,

    d_ij/4-5epsilon/4 <= dlow_ij <= d_ij.                   (3)

No square root or division by `sqrt(k)` occurs in the implementation.
Each projected coordinate is a signed dyadic sum with `O(log D+a)`
bits, and each squared distance is an integer sum divided by `k 2^(2a)`.
We can compute the one floor defining `e_ij` by an exact rational
comparison. All sizes, including `k` and the products in that floor,
fit a fixed number of benchmark logarithmic-width words under the
explicit work guards below.

## 4. Prefix certificate, risk and work

Use the same row-sum certificate, including the sentinels and integer
weights, as #551 with the new `e_ij` values. Equations (1) and (3)
give the same bound `2^(1-e_ij)` on the probability under `i` that `j`
beats its approximate likelihood score. Equation (2) and (3) show
`e_ij>=t+2log2(r+1)+8` throughout a reconstructible prefix when
`m>=2^20 s`: indeed `e_ij>=m d_ij/288-2` and
`2^20/(64*288)>56`. The row-sum calculation of #551 therefore certifies
the entire prefix through `B`, while any longer certified prefix still
has at most `2^-t/4` maximum error on its own candidate laws. The
independent training, projection and holdout construction gives a
total error at most `2^(-t-7)+2^(-t-4)+2^-t/4<2^-t`.

The fine-stage work beyond reading the holdout is

    O(M D L + M D log(n+2) + D M k + M^2 k).

The four terms respectively cover forward transforms, dyadic vector
rounding and likelihood scoring, signed projections including random
bits, and pair distances and row updates. Because `M<=5K`,
`k=O(t+L)` and `K<=D L`, the terms other than `M D log(n+2)` are
`O(D K L t)`. For that logarithmic term, maximality of `U` gives
`log(n+2)=O(log(U+1)+log(t+1))`. If `log2(U+1)<=4L`, the claimed
bound follows directly from (A). Otherwise `U+1>2^(4L)`, and
`D K<=2^(4L)` for `L>=2` (use `V<2` and
`K<=2L*2^(L/2)`). Then `D K log(U+1)=O(U^2)`, which is paid by
`U^4 t`. In either branch, `D K log(t+1)<=O(D K L t)`. Thus all
claimed fine-stage work is `O(U^4t)` and hence `O(nL+L)`.

On every input, guard all displayed work counts, random bit counts and
allocations by a sufficiently large absolute multiple of `nL+L` before
running the corresponding loops. These checks use saturated products and
fall back to a bounded output if they fail. They pass in the asserted
dense regime on good training. The work bounds hold on unlucky random
projections too, since the algorithm never retries a sign matrix. The
estimator uses the same guarded output and confidence input as #551.

The construction leaves the non-dense regime and the `B=L` boundary
open. Its use of random bits is distinct from the deterministic result
in #551.

Run `python3 docs/research/verify_506_projected_prefix.py` for bounded
checks of dyadic conversion, projected-distance inequalities, and the
certificate's integer exponent and row weights. These checks do not
establish the projection probability or a full reconstruction guarantee.

[550]: https://github.com/ottojung/assemblyp1/pull/550
[551]: https://github.com/ottojung/assemblyp1/pull/551
[jl]: https://doi.org/10.1016/S0022-0000(03)00025-4
