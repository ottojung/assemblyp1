# Issue #506: clean operational minimax milestone

The clean milestone was verified in Lean and merged to `main` on December 10,
2026 in [PR #531](https://github.com/ottojung/assemblyp1/pull/531). The 5% noise
and joint manuscript integration milestones are tracked in the
[research plan](joint-input-linear-goal-506.md#four-milestones-in-order).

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

## Comparison with Not-So-Greedy

Both algorithms reconstruct a circular sequence up to rotation and use
an Eulerian traversal. They build different graphs and prove different
guarantees.

| | Not-So-Greedy (Shomorony et al., 2016) | AssemblyP1 clean estimator |
| --- | --- | --- |
| Graph | Reads supply vertices and selected suffix–prefix overlaps supply edges. The final reduction adjusts edge multiplicities. | Read-length words supply edges between their length-(L−1) prefix and suffix. On its graph-based path the estimator recovers candidate multiplicities from sample counts and spells a candidate by a weighted Eulerian traversal. |
| Success guarantee | Corollary 1 guarantees the true spelling for a fixed observed sample when coverage and the triple- and interleaved-repeat bridging conditions hold. | The theorem bounds the probability of error over independent uniform-start samples on the primitive singleton-fibre class, uniformly over truths of length at most B. The estimator receives neither B nor the true length. |
| Time bound | Section 3 gives O(nL) for the error-free overlap construction and describes O(n log n) sorting in the pruning step. | Lean verifies O(nL) worst-case word-RAM time for the entire program on positive sample sizes, including input processing and explicit output. |

For example, suppose a length-four candidate has exact length-two spectrum
counts `AA: 2`, `AC: 1`, and `CA: 1`. Its graph has two loops at `A`,
an edge from `A` to `C`, and an edge back to `A`. A closed traversal
using each edge copy gives `A → A → A → C → A`, so the circular spelling
is `AAAC` up to rotation. This illustrates the spelling step after choosing
a candidate length and multiplicities.

The Not-So-Greedy comparison uses [Sections 2–3 and Corollary 1 of the
published paper](https://people.eecs.berkeley.edu/~courtade/pdfs/NSG.pdf).
The minimax comparison in this note is with the best randomized estimator
for the specified length-bounded class. Neither theorem gives a
head-to-head sample bound between these two algorithms.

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
AssemblyP1 declarations, no disallowed axioms).

For integration, [PR #531](https://github.com/ottojung/assemblyp1/pull/531)
records a successful strict full-library build (`lake build --wfail`, 10,013
jobs), an independent axiom audit of 34,202 AssemblyP1 declarations, and a
kernel replay of the public endpoints. The public endpoints are in
`CleanRAMResults`. Manuscript integration is milestone 4.

The integration also included a proof-only repair in
[`Issue94Transposition`](../../AssemblyP1/Issue94Transposition.lean) that
replaced two expensive enumeration proofs with congruence and arithmetic
arguments while preserving their statements.
