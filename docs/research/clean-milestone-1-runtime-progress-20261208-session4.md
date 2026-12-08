# Clean milestone 1: runtime formalization checkpoint 4

2026-12-08. Scope: only issue #506, error-free input-linear estimator.
Starting integration commit: `5faecd8`.

## Checked integration

- The actual near placement list, anchor membership and local histogram/filter evaluator are linked to the original mathematical candidates. The near score maximizer is proved correct under a local-index contract.
- The large integer guard, cap, rounded-count-vector evaluation and maximizer are linked to the original candidates. The accepted support contract can reject unrealizable support; the large score scan returns a length and exact count-vector equations without spelling each candidate.
- Both branches share one capped logarithm array; array-backed lookups agree with the certified fixed-point score. The winner is selected before the large realizer is called. Ties select the near winner.
- Proof-only key saturation permits arbitrary valid Euler spellings in place of the original classical choice without enumerating a universe at runtime.
- `CleanMainComposition.main_contract` connects the executable composition to the statistical theorem conditional on exactly the three primitive contracts below.
- `CleanActualScanBounds` verifies the near list bound, observed arc count, accepted large cap, actual height iteration envelope (including height zero), and shared log table work.
- `CleanBinaryInput.completeBits_eq` verifies the capped MSB-first exponent wrapper, decoded only after the rotation shortcut. `competitive_composed` transfers the statistical guarantee to the composed implementation.
- Integrated suffix-automaton allocation, link/transition updates, clone invariant and counted walks (`CleanSuffixAutomaton`, `CleanSuffixExtend`). `CleanSuffixArrayWalk` refines the primitives and both counted walks to actual arrays; each transition write rematerializes the four slots to avoid chains of update closures. Structural invariants transfer, and writes are bounded by supplied fuel. This is not yet a full suffix automaton.

## Exact remaining obligations

1. Candidate-local indexing: executable full suffix-automaton construction, substring/end-position semantics, linear amortized total, batch fixed-length window IDs and canonical representative IDs. The threshold semantics and array operations are proved separately.
2. Observed-support preprocessing: actual indexed adjacency construction and linear representative propagation and connectivity/realizability rejection. The existing abstract adjacency theorem does not discharge this runtime contract.
3. Euler realization: executable weighted Hierholzer traversal, proof of complete valid spelling, and linear operation accounting. A proof-only realization existence theorem is not sufficient.
4. Compose the three concrete implementations, eliminate the primitive hypotheses, prove the full unconditional bounded-word-RAM runtime, and run full repository CI. The current iteration bounds do not establish the missing primitive costs.
5. Only after the error-free milestone is fully checked, move to the 5% substitution model and then manuscript updates.

Verification: targeted elaboration of all 14 added Lean modules, combined import/axiom audit of 18 selected theorems including `competitive_composed`, with only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` in those dependencies. Full build not attempted (workspace 97% full, shared cached dependencies used). At `4ca130e`, 17 signed integration commits and 2,404 added Lean lines. No claims of completed full runtime formalization. No paper/main branch changes.
