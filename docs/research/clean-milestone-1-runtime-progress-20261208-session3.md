# Clean runtime formalization — checkpoint 3 (2026-12-08)

Scope: issue #506, clean model, uniform input-linear statistical estimator. This checkpoint builds on 18fbfa8. No noisy-model or manuscript work.

## Verified implementation progress

- CleanIndexedOverwrite, CleanObservedIndex: direct-ID deduplication, soundness/completeness of observed-support extraction, distinct edge cardinality.
- CleanTrieDenseIds, CleanVertexIndex, CleanObservedGraph: dense vertex IDs, exact indexed arcs and vertex bijection. The vertex trie uses at most 4|E|L node visits in the stated accounting.
- CleanGraphBalance, CleanLargeCountVector: actual integer array balance decision equals mathematical balance; rounded candidate validation equals ValidCounts assuming representative observations and connectedness.
- CleanLargeScore, CleanLargeEvaluation, CleanLargeLengthSelection: filter and score directly on integer count vectors, without spelling each candidate. Both directions of score transfer checked. bestLength_candidates proves that a winning length represents a retained positive-likelihood candidate attaining the largest score among all eligible large candidates up to the supplied cap; none means no eligible candidate.
- CleanACRotation, CleanExecutableShortcut: reuse the already verified array-based matcher for rotation testing. The executable outer guard and shortcut equal the mathematical wrapper. competitive_ruleAC transfers the statistical theorem under the existing main-branch contract. The main branch itself remains a parameter.
- CleanSuffixLinkThreshold: threshold mapping and equal-length window equality under an explicit suffix-automaton representation contract. This is not a proof of linear-time suffix-automaton construction or batch querying.
- CleanTableCost, CleanLogArray: bounded intermediate and score magnitudes; actual array of max(2,cap)+1 entries at precision n+L; exact bounded lookup and work-model bound 513(max(2,cap)+1)(log2(n+L+2)+1).

The draft KMP implementation was not integrated: its fallback was incorrect and its list accesses/appends did not establish linear time. AC reuse removes that separate obligation.

## Verification

All changed Lean modules were individually elaborated against cached dependencies. A combined import/axiom audit of 13 headline theorems passed with only propext, Classical.choice, Quot.sound. No full clean build/CI was run. At 078c8a4, 19 commits, 2436 inserted and 13 removed lines since 18fbfa8; working tree clean.

## Remaining obligations

1. Concrete suffix automaton and linear batched threshold IDs for near candidates.
2. Concrete bounded-degree adjacency, representative propagation (including nonbranching fallback), and connectivity.
3. Executable Euler traversal and spelling only the chosen vector.
4. Integrate capped logarithm lookup into the candidate evaluators, tie all work guards to actual implementations, finish the guarded main branch and prove its candidate contract and unconditional O(nL) bound.
5. Full build/CI, then proceed to the noisy milestone; paper later.

Unfinished agent drafts are isolated in their worktrees, not part of the checked branch. No end-to-end runtime claim yet.
