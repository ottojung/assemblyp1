# Clean milestone 1 — sessions 13–14, 2026-12-08/09 UTC

Issue #506, research/506-clean-formal-selection-20261208. The statistical
target is unchanged. No noise-model or manuscript changes, and no merge
to main.

## Verified checkpoints

* 5c069f1 and e4e83a0: actual near/large score and training bounds, filter
  products, guard arithmetic, capped confidence, and signed balance prefixes.
* ed03f3c: strict full build repaired without suppressing warnings.
* 994cb56: repair a concrete superlinear implementation defect. Lean's
  arity flattening compiled some partial applications to repeated table
  construction. Explicit array materialization outside lookup closures
  fixes log lookup, both suffix-index labels, junction flags, both directions
  of adjacency, and weighted edge/word lookup. The actual near scan uses
  explicit overlap iteration, with an equality theorem to the former
  decidable predicate. The generated C verifies the targeted sharing sites.
* 2f1e6cc: charge four vertex-dictionary constructions rather than two;
  include overlap list creation, minimum/filter passes, repeated lengths,
  total scans and final Euler realization. The revised bounds are
  20496(nL+L) visits and 61488(nL+L) corrected charge. Both are conservative
  source-level units, not exact machine instruction counts.
  CleanRAMArithmetic gives finite-word encodings and exact local arithmetic.
* CleanRAMCallSites instantiates widths at actual main-branch calls:
  the cap guard (even on rejection), every near candidate, every scanned
  large height, both filters and sparse scores, and signed balance updates.
  Signed multiplication and comparison are refined to sign-magnitude words,
  including both representations of zero.

## Word-RAM interpretation and phase schedule

Let W = floor(log2(nL+L+2))+8 and use 16W-bit words. The model has
constant-cost random word access, addition, subtraction, comparison,
multiplication, integer division and remainder. A signed integer takes
a sign and magnitude; negative and positive zero compare equally.
All recursion, loops, bounded-field record creation, and memory accesses
are charged. No operation on an arbitrary-length genome or string is
a primitive. The older docstring near CleanLinearRuntime.wordSize_sufficient
claiming that all arithmetic fits 2W is superseded by the actual
fixed-point and score bounds in CleanTableCost, CleanScoreWordBounds,
CleanGuardWordBounds and CleanRAMArithmetic. That older theorem proves
only the input dimension bound.

Input is an explicit read array plus the confidence exponent in canonical
MSB-first binary, accessible sequentially. The confidence suffix need not
be copied or even read after saturation. For n=0 return the length-L
fallback; otherwise input inspection and output writing are charged.
This is a RAM interpretation, not a guarantee about loading an enormous
confidence file before executing the algorithm.

| Source phase | Word-RAM schedule | Verified visit/size support |
| --- | --- | --- |
| Confidence and shortcut | Saturating decoder; trie of the anchor; fixed-alphabet matcher scans doubled read symbols; stop on mismatch | CleanBinaryInput, CleanACRotation, CleanEndToEndVisits.shortcutVisits_le |
| Read/vertex dictionaries | Four child pointers per trie node; create bounded records; traverse at most L characters per lookup/insert; flatten once, make dense arrays | CleanFixedTrie, CleanTrieRuntime, CleanPrimitiveInvocation, CleanPipelineRuntime.dictionaryVisits_le |
| Observed graph | Dense per-vertex degree arrays, bounded adjacency (DNA alphabet of size four), owned mark arrays, graph walks; indexed representative table; lexicographic fallback comparisons charged by L | CleanConnectivityRuntime, CleanGraphAssignmentVisits, CleanPipelineRuntime.graphVisits_le |
| Log array | Read bit length by repeated halving, powers by repeated doubling, normalize arguments, two fixed-point series; each iteration uses a constant number of bounded-word operations; store each value once | CleanLogTableActualCost, CleanTableCost, CleanActualScanBounds.shared_table_work_le |
| Near scan | Enumerate only guarded placements; scan overlap explicitly; generate circular text of length at most 2G; bounded-alphabet suffix automaton with fixed-size transitions, owned update arrays and batched suffix-link labels; count representative cells, match against shared trie, score and compare | CleanPlacementScan, CleanSuffixRedirectMembership, CleanSuffixRuntime, CleanNearRuntime.nearVisits_le |
| Large scan | Guard caps height and work; read representative counts by direct array access; round, validate balance, filter and sparse-score by edge/vertex passes; retain best candidate descriptor | CleanActualScanBounds, CleanPrimitiveInvocation.largeGuard_scan_le, CleanPipelineRuntime.largeVisits_le |
| Winner | If large candidate selected, one weighted Euler traversal with degree-bounded adjacency, explicit stack, checker, and spelled output; near winner already has its indexed representation | CleanStackRuntimeWordRam, CleanWinnerRuntime, CleanPipelineRuntime.winnerVisits_le |
| Final output | Materialize returned genome symbols into array, constant-size descriptor/element access; no recomputation of chosen genome | CleanExplicitOutput.output_size, CleanFinalCertificate.decodeOutput_output |

Interpret persistent trie links as pointers, constant-size tuples and list
cells as fixed-field records, and owned arrays as mutable indexed buffers.
Sharing read-only tables does not require copying on lookup. Array growth
and range creation are charged per entry (or reserve the known cap and
use an index). The near candidate descriptors share the original reads;
the generated word accessors have fixed depth, rather than a chain of
unbounded compositions. No arbitrary precision real logarithm is
evaluated by the estimator. The actual log-loop numerators fit the
word-width chosen above; the prefix and score bounds include rejected
candidates. Allocation may be charged to the same bounded-record visits.
CleanRAMCallSites.addresses_fit proves that even a schedule reserving
64 words per charged visit plus one null address fits the chosen width;
this is a width result, not an allocator simulation.

Under this source-level schedule, each charged visit is at most a fixed
number of RAM operations. This supplies the conventional algorithmic
O(nL+L) argument. The formal theorem itself is
CleanFinalCertificate.certificate: output length <= n+L, source charge
<= 61488(nL+L) on every input, and error <= delta at
n >= 10^10 Nstar(B,L,delta). B is not an algorithm input.

## Verification boundary

The exact output and statistical theorem, iteration and arithmetic bounds,
and local finite-word refinements are Lean-checked. The mapping of
bounded-record visits onto a word-RAM schedule is an explicit source
audit, not a mechanically verified compiler or a complete small-step
machine execution theorem. The generated C regression checks specific
allocation-placement sites under the pinned Lean toolchain; it is not
a proof of native runtime, memory ownership in all compiler executions,
or a benchmark. It should be rerun if the compiler or these closures
change. Do not reinterpret 61488 as an exact machine instruction bound.

The strict library build and targeted code-generation regression must
pass before advancing. If a complete machine operational refinement is
required for acceptance, that remains open; do not silently substitute
the source charge for that theorem.

Final strict local build: 9643 jobs, exit 0, no warning, error or sorryAx
lines; all nine generated-C sharing checks pass.
