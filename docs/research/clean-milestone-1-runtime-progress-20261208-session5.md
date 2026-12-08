# Clean milestone 1 — runtime checkpoint 5 (2026-12-08)

Scope: issue #506, error-free, variable L, unknown genome length. The 5% model and paper remain deferred until milestone 1 is complete.

Integration baseline 1739546; implementation checkpoint c1a700f. The following 14 Lean files add 3,146 lines across 15 signed commits.

## Verified implementation progress

- CleanSuffixArrayStep, CleanSuffixArrayBuild: actual array-backed extension and whole-text construction, structural invariants, prefix-state lengths, capacity 2m+1. CleanSuffixAmortized and build_walk_bound prove the initial suffix-link walks create at most 4(2m+1) transition slots. Clone-redirection work is not included in that bound.
- CleanSuffixBatch: array counting buckets and one-pass threshold labels in nondecreasing state length, with exact coverage and uniqueness. CleanSuffixLiveIndex restricts semantics to allocated states, and proves circular-window ID equality conditional on the remaining Semantic contract for the actual builder.
- CleanDenseAdjacency, CleanDenseReachability, CleanDenseConnectivity: actual incoming/outgoing adjacency arrays, mark-array traversal with fuel 1+dV, connectivity correctness for bounded-degree graph. CleanObservedConnectivity establishes degree <=4 in each direction for distinct observed reads. CleanConnectivityTransfer proves equivalence to original read support connectivity. CleanGraphGuard connects this guard to the three-block estimator; rejecting disconnected support is safe, and representative preparation is now only required on connected inputs.
- CleanChainPropagation: proof-only chain representative equals the canonical representative on realizable support. Actual linear array propagation and its complete contract are still required.
- CleanStackEuler: weighted stack traversal with actual residual array, conservation, and vertex-stack exhaustion with 2h+1 fuel. A linear checker is sound; a passing tour exists for balanced weakly connected support. It remains to prove this particular run produces a passing tour (including all-zero residuals), then wire spelling to RealizerValid.
- CleanPrimitiveSmoke: executable regression guards for all binary texts of length 0..8 (511 texts), all nonempty substring lengths and pairs of starts; two connected and one disconnected graph, plus a balanced weighted Euler example. These are checks, not a general semantic proof.

## Audit and blockers

Combined Lean import and axiom audit of 20 selected theorems passed with only propext, Classical.choice, Quot.sound. No new axioms or sorryAx in these dependencies. All added modules were individually compiled using the shared cached dependencies; full CI not run (workspace filesystem 97% full).

The end-to-end statistical theorem remains conditional. Outstanding obligations: actual suffix automaton end-position semantics and amortized redirection bound; local representative indexing including linear lexicographic minimum rotation; actual array representative propagation on observed support including safe rejection of other nonrealizable graphs; completeness of weighted Euler run and exact spelling; final composition and unconditional worst-case nL bound. No claims of milestone completion, no main or paper changes.
