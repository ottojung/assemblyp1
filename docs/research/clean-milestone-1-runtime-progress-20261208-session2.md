# Clean milestone 1 — second runtime verification session (2026-12-08)

Scope remains the error-free, uniform-in-L, input-linear, statistically optimal estimator of issue #506. This is a research-branch checkpoint, not a completed end-to-end algorithm or a paper change.

## Newly checked modules

- CleanTrieChildIndex, CleanTrieTrace, CleanTrieParents, CleanTrieContract, CleanTrieLanguage, CleanMatcherCorrect: the concrete breadth-first trie and Aho–Corasick matcher satisfy the full label/child/terminal contract. No external matcher correctness assumption remains.
- CleanCircularMatcher: exact circular windows from a scan of G+L-1 symbols, at most 2G when L <= G.
- CleanReadDictionary: the three-block dictionary counts equal the actual sample multiplicities; 2(a+b+c)(L+1) dictionary node visits.
- CleanCandidateHistogram, CleanCandidateLocalScore: actual array fold and exact score for a candidate, given exact window IDs (IndexCorrect).
- CleanCanonicalRepresentatives: lexicographically least support edge instead of arbitrary classical choice when no junction exists. All structural statistical bounds survive; CleanExecutableContract now uses this family, and competitive_rule checks again.
- CleanLocalFilter, CleanCandidateEvaluation: exact integer filtering, anchor identity and holdout score using one shared candidate-local histogram; correctness requires exact window IDs, representative index coverage, and an anchor present in the shared dictionary. Log lookup is passed to the routine rather than constructed repeatedly.
- CleanLinearTraversal: proof that disjoint chains from junction-tail seeds partition the realized support, yielding exactly |E| edge visits and count-preserving representatives. Its successor/predecessor definitions are mathematical specifications, not constant-time executable adjacency arrays.
- CleanArrayBalance, CleanArrayFold, CleanArrayFlow: two-endpoint integer updates, full pointwise net-flow invariant (including loops), and executable zero-balance decision on indexed weighted edge lists.

Targeted Lean elaboration and printed axiom checks passed with only standard Lean axioms. The use of indexed arrays/tries is not itself a proof of the entire runtime in a word-RAM model.

## Remaining gates

1. Concrete linear-time substring IDs for the near-candidate L and L-1 windows, with lexicographic minimum fallback; prove bounded-word costs.
2. Construct sparse indexed support graphs and constant-time chain successor arrays; instantiate the partition theorem with the actual traversal and representative-ID list (including deterministic nonbranching fallback).
3. Bridge indexed weighted edge lists and flow decision to the support/vertex sets; construct connectivity check, integer count-vector generation and executable deferred Euler tour/spelling.
4. Finish log-table precision/cap and intermediate word-width bounds, and linear rotation-matching implementation. Keep unfinished agent drafts separate until checked.
5. Compose the actual generator, shortcut, scoring, and streaming selection; discharge the canonical CleanExecutableContract and unconditional work/storage budgets. Run full build/CI before paper integration.

No 5% noise work, paper changes, or merge to main in this checkpoint.
