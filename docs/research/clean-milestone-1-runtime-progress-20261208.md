# Clean milestone 1: runtime checkpoint (2026-12-08)

The statistical theorem from 2292b9d remains unchanged. This checkpoint closes several implementation bridges, not the end-to-end linear-time theorem.

## Checked
- Histogram grouping, candidate-local sparse coverage/score folds, exact integer frequency filtering (CleanHistogramScore, CleanSparseCoverageScore, CleanIntegerFilter).
- Fixed-alphabet trie insert/lookup and histogram invariants; two bounded traversals per read, at most n(L+1) nodes (CleanFixedTrie, CleanTrieHistogram, CleanTrieFlatten).
- Aho-Corasick transition semantics, materialized row construction and single-pass terminal reporting under an explicit trie ordering/label/child contract (CleanACSemantics, CleanACBuild, CleanACStream). The executable pipeline passed 1360 small text regression cases (CleanDictionaryMatcher).
- Statistical transfer across equal length/law candidate keys and arbitrary valid argmax tie-breaking; streaming descriptor selection and deferred realization (CleanCandidateKeyTransfer, CleanEncodedSelection, CleanExecutableContract). The final minimax transfer is conditional on the actual main rule satisfying the contract.
- Bounded overlap scan exactly equals the prior near-placement predicate; at most 3L overlap plus output entries (CleanPlacementScan).
- Indexed Euler support sums and bounded tour existence, one-pass balance fold semantics (CleanIndexedEuler, CleanIndexedBalance); not yet an executable linear Euler proof.
- Log-table cost and rotation check semantic lemmas (CleanTableCost, CleanRotationCheck); see remaining obligations.

## Remaining
Prove flattening satisfies the full indexed trie contract; near-candidate suffix-tree extraction; actual linear representative traversal, array balance and stack Euler; log-table precision parameter n+L versus table cap and intermediate word widths; linear rotation matcher; fusion and actual operation-count bound. Finish full CI and only then update paper. No noisy-model changes. Targeted Lean module checks, not a full clean repository build. Uncommitted agent drafts are not included in this checkpoint.
