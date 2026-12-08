# Clean milestone 1 runtime — session 7

Scope: issue #506, clean length-blind estimator only. No noisy model, manuscript changes, or unrelated work. Started 2026-12-08 19:26:36 UTC; combined verification completed at 19:54:36 UTC. Final session duration is checked separately with date.

## Integrated progress

- Weighted stack Euler traversal: run_closed_exact and run_checkTour establish exact closed traversal and checker acceptance. The min-rotation implementation now has a proved minimum, termination, and actual comparison bound of 6h.
- CleanConcreteComposition: concreteIndexed uses actual Euler and minimum rotation. competitiveIndexed retains only SuffixValid and RealizablePrepValid as implementation hypotheses.
- Suffix end-position append identities, longest repeated suffix split, exact duplicate-free transition update traces and disjoint clone update sets are verified.
- ChainImageCover and BuildChainCover isolate the remaining image-coverage property on reachable successful extensions. extendC_cost, step_cost, fold_cost and build_writes_le prove the actual builder's telescoping transition-write bound 3m+1, conditional on this coverage.
- Array propagation: degree counts, junctions, successor/predecessor agreement, chain coverage, uniqueness and representative correspondence. The integrated reference computations are not yet a linear preprocessing implementation: they can repeat scans; observed counts are not wired. The shared-array assignment remains isolated WIP.
- Shared input, shortcut scan and shared log-table accounting are checked against the existing cost envelope, still conditional on remaining primitive budgets.

## Verification

Targeted pinned Lean checks and combined axiom audit succeeded; no sorryAx in audited results. CleanConcreteSmoke and CleanSuffixCostSmoke both pass. Regression enumeration: 3,279 ternary genomes for minimum rotation, 4,923 genome/read-length pairs for local index and canonical representatives, 9,841 ternary words through length eight for actual suffix-chain image coverage and transition counters. Finite testing does not discharge universal contracts.

## Remaining

1. SuffixValid and universal chain-image coverage.
2. Single-pass shared graph representative assignment, observed counts and RealizablePrepValid.
3. Integrate concrete primitive budgets into unconditional worst-case O(nL) theorem, then full clean CI.

Full CI not attempted because the shared server filesystem is at 98% utilization. Existing unrelated caches were left untouched. Verified changes were signed and pushed to the research branch; no merge to main.
