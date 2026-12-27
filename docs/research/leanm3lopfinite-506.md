# Lean M3: LO-P finite second-half theorem (Markov + union bound) (#506)

Status: kernel-targeted Lean support packet (small exact proof step). Not a
milestone-2/3 completion claim. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Lean modules

- `AssemblyP1/LikelihoodRatioMarkov.lean` (extended): added
  `lr_markov_pi_subpmf`, the sub-pmf product form of the Markov soundness
  bound (repair of audit item R-MU-2 of
  [lo-p-markov-union-506-review.md](lo-p-markov-union-506-review.md)).
- `AssemblyP1/LeanM3LOPFinite506.lean` (new): `lop_second_half_finite`,
  combining `LengthOrderedErrorBound.error_le_sum` (finite union bound) with
  per-rival Markov/completeness mass hypotheses into the LO-P finite
  second-half bound `bad mass <= δ/4`.

## What is proved

`lr_markov_pi_subpmf`: for a true law `p` (mass 1) and a rival law `q` with
mass at most 1, the product law on `Fin n → Ω` assigns mass at most `1/Q`
to read vectors whose product likelihood ratio is at least `Q`. This removes
the `∑ q = 1` hypothesis of `lr_markov_pi` and matches the LO-P soundness
step (M) for sub-probability rival laws.

`lop_second_half_finite`: given a finite candidate set, truth, nonnegative
weights, and constants `Q, δ, k`, if every longer-or-equal rival has
soundness mass at most `1/Q` and every shorter-or-equal non-equivalent rival
has completeness mass at most `δ/(8k)`, and the resulting budget is at most
`δ/4`, then the bad-sample mass is at most `δ/4`. This is the union-bound
combination (U)/(UB) of [lo-p-markov-union-506.md](lo-p-markov-union-506.md) §3-4.

## What is not claimed

- No instantiation with the noisy read model (`tupleLikelihood`/`IsPmf`);
  that remains the next packet.
- No milestone 2 or milestone 3 completion.
- No fast (`O(nL)`) version (Theorem LO-F).

## Build / axiom check

Build attempted with `lake build AssemblyP1.LikelihoodRatioMarkov` and
`lake build AssemblyP1.LeanM3LOPFinite506`. In this worktree the build
environment hung on package git-cleanliness checks (`git diff --exit-code HEAD`
in D state on the slow disk) and the required dependency oleans
(`LengthOrderedRule`, `LengthOrderedErrorBound`) are absent from
`.lake/build`, so a clean focused build could not be completed here. The
code is written to follow the existing compiled APIs (`lr_markov`,
`error_le_sum`) exactly; the arithmetic steps use `Finset.sum_const` and
`nsmul_eq_mul`. Axiom check to be recorded once a build succeeds:

```
#print axioms AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi_subpmf
#print axioms AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite
```

Expected: only standard `propext`, `Classical.choice`, `Quot.sound` (no
`sorryAx`, no new axiom), matching the existing modules.

## Ledger

- Question: Add one small exact Lean lemma/theorem combining Markov+union
  bound into the LO-P theorem statement over finite read spaces.
- Result: Added `lr_markov_pi_subpmf` (sub-pmf product Markov) and
  `lop_second_half_finite` (LO-P finite second-half bound). No
  `sorry`/`admit`/`axiom`.
- Epistemic class: Lean theorem statements/proof steps (not yet
  kernel-checked in this environment; build blocked by environment I/O).
- Assumptions: finite sample space; nonnegative weights; per-rival mass
  hypotheses as stated.
- Evidence: code review against existing compiled APIs.
- Failed approaches: focused `lake build` blocked by environment disk I/O.
- Recommended next packet: instantiate `lr_markov_pi_subpmf` and
  `lop_second_half_finite` with `tupleLikelihood`/`IsPmf` and the noisy read
  law; then Lemma PC.
- Branch/commit: `research/506-s51-leanm3next-20261226`.