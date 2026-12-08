# Clean milestone 1 — runtime checkpoint, session 6

Issue #506. Scope unchanged: error-free, unknown genome length, variable read length, absolute-constant minimax sample competitiveness, worst-case input-linear word-RAM work. No noisy-model or paper changes.

Baseline: `75354dd`. Integrated implementation checkpoint: `abc982c` (15 commits, 14 Lean files, 1,919 added lines).

## Checked results

- `CleanLocalJunctions`: occurrence buckets detect distinct incoming/outgoing window types, even when a read occurs repeatedly. Correctness uses equality-reflecting IDs for both window lengths.
- `CleanNearIndex`: constructs the actual local index with the suffix automaton, batched thresholds, and representative extraction. `near_indexer_contract` reduces the semantic obligation to `SuffixValid` and `MinValid`. `nearList_length_gt` establishes the size precondition; capacity and representative count are bounded. `CleanLocalWorkBounds` checks total bucket entries and linear post-index scan work.
- `CleanStrongConnectivity`, `CleanStrongSupport`, `CleanRealizableGuard`: the forward/reverse search accepts precisely realizable nonempty observed supports. The proof constructs a covering closed walk only existentially; no potentially long witness is computed at runtime. The graph-preprocessing contract now needs representative correctness only on realizable support.
- `CleanArrayPropagation`: actual array degree counts and dense word/index correspondence; propagation itself is not finished.
- `CleanStackSpelling`, `CleanDenseSpelling`, `CleanWeightedRealizer`: array-backed genome spelling from a certified tour, actual weighted graph, conservation-compatible multiplicities, balance and connectivity transferred from the candidate. `realizer_valid` depends only on `RunValid`, the completeness of the actual stack traversal.
- `CleanWeightedWorkBounds`: outgoing degree at most four; row examination budget at most 8h+4 with existing traversal fuel 2h+1.
- `CleanSuffixEndpos`: end-position append split, structural prefix-chain partition, and prefix-length invariants; does not prove general end-position semantic equivalence of the built automaton.
- `CleanConcreteComposition.competitive`: actual binary-confidence estimator composed with concrete near index, guarded representative routine, and weighted realizer; conditional minimax theorem with exactly four remaining semantic contracts in the statement.
- `CleanConcreteSmoke`: directed acyclic support rejection, directed cycle acceptance, weighted cycle spelling, branching local-index IDs and representatives; 125 positive balanced weighted two-vertex graph certificates pass. Regression evidence is not a proof of general Euler completeness.

## Remaining obligations

1. General suffix-automaton semantic invariant and linear amortized clone-redirection bound.
2. Correct and linear minimum-rotation fallback.
3. Executable linear representative propagation on realizable support.
4. General completeness of the weighted Euler stack traversal.
5. Assemble all actual primitive work bounds into an unconditional worst-case O(nL) theorem, and only then expose the completed clean result in the paper.

All committed modules individually compiled with existing dependencies; selected theorem axiom checks use only standard Lean axioms. A full independent repository build/CI is not claimed; the shared filesystem is nearly full. Keep speculative or incomplete parallel-agent changes out of the verified integration branch.
