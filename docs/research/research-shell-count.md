# Fixed-L uniform local-ball count (5): checked core and remaining gap

Issue #506, 2026-12-08 UTC, round 10. Fixed read length `L >= 2` throughout;
there is no variable- or growing-L claim. The target is equation (5) of
`docs/research/fixed-L-exact-minimax-506.md`: for each truth and `x >= 0`,
the number of valid competitors of length at most `2B` with
`B^(a/2) H(q,q') <= x` is at most `C_{L,epsilon} (1+x)^(2D)`, uniformly in
`B`, where `D = 4^L`, `a = 3` for clean reads and `a = 4` for informative
substitution noise.

## What is kernel-checked

The module `AssemblyP1/FixedLShellCount.lean` is checked under the pinned
Lean 4.34.0 toolchain. A targeted `lake build AssemblyP1.FixedLShellCount`
passes. Every printed endpoint depends only on `propext`, `Classical.choice`
and `Quot.sound`; no `axiom`, `sorry` or `admit` is introduced.

It proves the finite count-vector/PMF packing core in the following form.
A count vector `c : iota -> Nat` has length `countLen c = sum_i c i` and law
`countLaw c i = c i / countLen c`.

* `abs_inv_len_sub_le`: if both laws have minimum positive masses `1/g`
  and `1/h` on a common support and are sup-norm close by `C*H`, then
  `|1/g - 1/h| <= C*H`.
* `abs_inv_sqrt_len_sub_le`: the same comparison for the square-root
  minima `1/sqrt g`, `1/sqrt h` and Hellinger affinity, using
  `SingletonLengthSeparation.length_gap_le_sqrt_gap` in the next step.
* `clean_length_diff`: in the clean regime, with scale `B*sqrt B`,
  `|h-g| <= 8 * (B*sqrt B) * H`.
* `noisy_length_diff`: in the noisy regime, with scale `B^2`,
  `|h-g| <= 2*C * (B^2*H)`.
* `count_eq_of_same_length`: at one fixed length, two candidates in the
  same scaled sup-norm band have equal count vectors, because integer
  count vectors differ by at least one lattice spacing.
* `support_eq_of_small`: below the threshold the truth and candidate
  supports coincide, using the minimum positive mass and the length
  ceiling.
* `fine_card_le`: with a length bound and uniqueness at each length,
  the ball contains at most `2*ceil(K*x)+1` count vectors.
* `coarse_card_le`: count vectors of length at most `2B` over `D` read
  types number at most `(2B+1)^D`.
* `ball_card_le_max`: the explicit bound
  `max (2*ceil(K*x)+1) ((2B+1)^D)`.
* `card_le_poly_of_split`: if the fine argument applies below `x0*beta`
  and the coarse bound above it, and `B <= beta^2`, then the ball is at
  most `max (2*K+3) ((2/x0^2+1)^D) * (1+x)^(2D)`.

The channel bridges are also checked:

* `abs_countLaw_sub_le_noisyRadius`: a coordinate is bounded by
  `(sqrt 2 / |signal epsilon|^L)` times the noisy Hellinger radius,
  directly from `NoisyRecovery.coordinate_gap_bound`.
* `abs_countLaw_sub_le_cleanRadius`: the clean analogue with constant
  `sqrt 2`.
* `countLaw_readCount`, `minimum_positive_mass_countLaw`: for a genuine
  genome, the count-vector law is the uniform-start read law and its
  minimum positive mass is `1/G`, restating the existing kernel-checked
  `SingletonLengthSeparation.minimum_positive_mass`.
* `isRotation_of_readCount_eq`: on a primitive singleton genome, equal
  read spectra force rotation. This is the injectivity input that turns
  count vectors into candidate rotation classes.

## Proof shape

For a truth of length `g <= B` and a candidate of length `h <= 2B`, the
channel comparison gives `||p - p'||_inf <= C H`. If a coordinate is
positive on one side and zero on the other, its minimum positive mass is at
least `1/(2B)`, so support equality holds for `B^(a/2) H < c B^(a/2-1)`.
On the common support, comparing the coordinates attaining `1/g` and `1/h`
gives the length bounds above. At a fixed length `h`, two distinct integer
spectra are at distance at least `1/h >= 1/(2B)`, so the same sup-norm band
contains at most one. Thus the fine part counts lengths, not genomes, and
the coarse part caps all lengths by `(2B+1)^D`. No union bound over an
exponential family of lengths is used.

## Precise remaining gap

The literal statement (5) is about primitive singleton rotation classes of
actual DNA genomes, not an arbitrary finite set of count vectors. The
checked abstract theorem needs the following concrete assembly, which is
not yet in the module:

1. **Class-to-count-vector set.** Build a finite set `C` of count vectors
   from the primitive singleton rotation classes with lengths in `[L,2B]`
   (for example via `PrimitiveP2FiniteClass.shortGenomes (2B)` filtered by
   primitivity and `spectrumFibreCard = 1`), and prove that its cardinality
   is the class count. `isRotation_of_readCount_eq` already proves that
   different representatives of one spectrum are rotations, so the only
   missing bookkeeping is the quotient/fibre cardinality.
2. **Threshold instantiation.** Feed the checked `H` bridges, support
   lemma, length lemmas and fixed-length lemma into `ball_card_le_max`
   with `beta = B`, `K = 2*sqrt 2/|signal epsilon|^L` in the noisy regime,
   and `beta = sqrt B`, `K = 8` in the clean regime. The dimensionless
   `x0` is any fixed value below both `1/(2C)` and `1/(4C)`.
3. **Final constant.** `card_le_poly_of_split` then yields (5) with the
   explicit constant above. The constant is not optimized; only its
   dependence on fixed `L` and `epsilon` matters.

Items 1-3 are finite-set and arithmetic glue over statements already
checked here and in `SingletonLengthSeparation`; the analytical inequalities
that were the substance of (5) are kernel-checked in the abstract form. No
main-branch file is edited and no subagent is used.

## Round 15 integration

FixedLGenomeShell.lean now performs the concrete instantiation. Its
finite set spectra L B is the image of all admissible genomes of length
at most 2B under readCount; equal spectra identify the same rotation
class by isRotation_of_readCount_eq. The set therefore counts the
distinct admissible spectra, with no multiplicity from rotated spellings.
Both clean_genome_shell and noisy_genome_shell pass direct Lean checking
with only standard axioms. They give the full polynomial local-ball
bound with scale B sqrt(B) and B^2 respectively and explicit constants.
No asymptotic normality or sharp information minimum is claimed by
these finite packing results.
