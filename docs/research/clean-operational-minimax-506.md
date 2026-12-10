# Issue #506: clean operational minimax milestone

Status: theorem-level Lean verification of the listed endpoints was
completed in the 2026-12-10 session-40 research snapshot. Repository-wide
integration validation is a separate gate.
This note is not a manuscript update and does not assert any 5% noise result.

## Exact statement

For oriented, uniform-start, error-free i.i.d. length-L reads from a
primitive circular DNA genome S with singleton own-length spectrum fibre
(`spectrumFibreCard S L = 1`), let `N*(B,L,δ)` denote the least sample
count m at which an unrestricted randomized comparator has rotation error
probability at most δ, uniformly over that class with L ≤ |S| ≤ B.
The comparator may depend on B, L, m and δ and has no computation bound.
The implemented estimator receives L and the reads, neither |S| nor B.

For `2 ≤ L ≤ B` and `0 < δ ≤ 1/8`:

* At `B = L`, the minimax threshold is exactly one.
* At `B > L`, set `F = B²(B-L)/L` (a real number). The proved bounds are
  `F log(1/δ)/24 ≤ N* ≤ ceil(360000000 F log(1/δ)) + 1`.
* A single fixed deterministic RAM program attains error at most `δ`
  on the whole class for every `n ≥ 10000000000 N*`.

These are finite-sample statements, not a limit as B grows. The constant
factor is deliberately not optimized: the leading coefficients in the
minimax sandwich differ by a factor 8.64·10⁹ (with rounding and +1 in
the upper bound), and the estimator is guaranteed at 10¹⁰ N*.

## Operational model

The machine is the fixed `CleanRAMComplete.code`, on 32 word registers,
word-addressed memory and a sequential read-only confidence tape. The
word width is `16 * (Nat.log 2 (n*L+L+2) + 8)` bits, a function of the
input dimensions. This is a logarithmic-width word-RAM family with one
fixed program, not a fixed-width machine. Addition, subtraction,
multiplication, division, remainder, comparisons, loads, stores, bit reads
and structured-control dispatches each cost one bounded-word RAM step.
This is not a bit-complexity or separate space-complexity theorem.
The input is exactly the explicit row-major array of `nL` DNA words,
with r30=n, r26=L, and input base 0. The output convention is a prefix:
register 27 holds the length and addresses 0 through length−1 hold the
DNA words. Memory beyond the output prefix is not specified.

The confidence input is the canonical big-endian binary encoding of
`s = ceil(log₂(1/δ))`, with zero encoded as the empty tape. Conversion
from an arbitrary real number to this input is not a RAM instruction.
The operational theorem works for every normalized confidence tape and
every explicit input with L ≥ 2, including atypical data and zero reads.
Normalization means an empty tape or a tape beginning with one; arbitrary
leading-zero padding is not covered by the runtime claim. Saturation
allows the machine to stop reading once the exponent exceeds its useful
range. The bound is independent of the total confidence-tape length.
The packaged bound is `690580 * max(1,n) * L` charged steps; hence
`O(nL)` for positive n and `O(L)` for zero reads. The sharper
`halts` bound is `343890*(n*L+L)+2800`; `joint_linear` gives
`690580*n*L` for positive n. The zero-read case is a runtime guarantee
only; in the specified benchmark zero reads cannot be feasible.

The Lean interpreter is a mathematical semantics of the RAM, not a
claim about the wall-clock performance of Lean's implementation of
functional memory. The actual output is decoded from RAM and proved
equal to the concrete estimator used in the statistical theorem. Its
length is at most n+L by `CleanExplicitOutput.output_size`; each output
cell contains the corresponding DNA symbol, not a compressed descriptor.
No idealized estimator, unbounded real operation, or precomputed
input-dependent data structure is invoked by the RAM instruction set.

## Comparator

The finite-output comparator definition `CleanMinimaxDefinition.Feasible`
is now proved equivalent to arbitrary probability kernels on finite DNA
genomes, one distribution per read tuple, with nonnegative summable mass
function of total mass one. For fixed `B`, the set of
all genomes of length at most `B` is finite. Moving probability outside
this set to a default genome cannot increase error on any truth in the
bounded class. The converse extends a finite distribution by zero.
Consequently the finite-support and unrestricted feasible sample-count
sets and their minimax thresholds are exactly equal, not merely
asymptotically comparable.

## Proof architecture

The result is organized as a source-estimator proof and an operational
refinement of that *same* estimator.

1. `CleanAllLengthsStructure`, `CleanJunctionRepresentatives` and
   `CleanSupportRepresentatives` establish the structural count and
   representative properties of the promised class. `CleanBoundaryL`
   and the adjacent-length lower-bound modules establish the testing
   lower bound, including the full-length boundary.
2. `CleanStatisticalTheorem`, `CleanCertifiedScore` and
   `CleanMinimaxResult` close the finite-sample statistical upper and
   lower bounds. `CleanConcreteComposition` discharges the suffix-index,
   graph-preparation, and Euler-realization contracts for the concrete
   source estimator; `CleanExplicitOutput` connects it to explicit
   indexed input and materialized output.
3. `CleanRAMMachine` and `CleanRAMMachineStep` define the bounded-word
   instruction language and deterministic dispatch semantics.
   `CleanRAMOuterLayout` and the local operational modules establish
   scratch-layout, arithmetic, memory-frame, and loop-cost invariants.
   `CleanRAMMainController`, `CleanRAMBaseController` and
   `CleanRAMComplete` compose the actual fixed program, including all
   guarded fallback and shortcut paths.
4. `CleanRAMEndToEnd` connects the initial read memory to the final
   explicit output. `CleanRAMVerified` identifies the result of a
   deterministic first-halt interpreter with the proved source
   estimator. `CleanUnrestrictedComparator` removes the finite-output
   comparator restriction; `CleanRAMMinimax` and `CleanRAMResults`
   combine these results.

The integration includes the transitive source dependencies of these
endpoints. General mathematical helper modules may contain statements
beyond the clean case; their inclusion does not assert a new noisy
algorithm or a noisy minimax theorem.

## Lean endpoints

| Module | Declaration |
| --- | --- |
| [CleanRAMEndToEnd](../../AssemblyP1/CleanRAMEndToEnd.lean) | halts, joint_linear |
| [CleanRAMConfidence](../../AssemblyP1/CleanRAMConfidence.lean) | encode_spec |
| [CleanRAMVerified](../../AssemblyP1/CleanRAMVerified.lean) | machine_spec, estimate_eq, uniform_clean_machine |
| [CleanUnrestrictedComparator](../../AssemblyP1/CleanUnrestrictedComparator.lean) | feasible_iff |
| [CleanRAMMinimax](../../AssemblyP1/CleanRAMMinimax.lean) | threshold_eq, boundary_one, minimax_bounds, competitive_minimum, uniform_clean_machine |
| [CleanRAMResults](../../AssemblyP1/CleanRAMResults.lean) | clean_length_blind_linear_competitive, clean_minimax_sample_bounds |

In session 40 the main operational/minimax endpoints were checked with
warnings treated as errors, and their axiom reports contained only
`propext`, `Classical.choice`, and `Quot.sound`. Session 41 additionally
replayed six final modules through the Lean kernel on the source-equivalent
research checkout and audited the clean imported environment (26,026
AssemblyP1 declarations, no disallowed axioms). These are not substitutes
for the final full-library build and its own review gates.
The dedicated research-results module keeps the manuscript-linked
`Headlines` and `MainResults` interfaces unchanged until milestone 4.

The integration candidate is based on main and adds the dependency closure
of the clean endpoint; it does not merge the separate noisy research
branch. The independent proof-only repair in `Issue94Transposition`
(replacing two expensive enumeration proofs by their already-proved
congruences and arithmetic) preserves both statements and belongs in a
separate build-repair commit.

No assertion about the 5% noise milestone is made here.
