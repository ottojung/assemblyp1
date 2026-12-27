# Independent audit: Lean M3 next-step branch `research/506-s51-leanm3next-20261226` (#506)

Audit-first packet. Target branch: `origin/research/506-s51-leanm3next-20261226`
(commit `038ded21daeffb0d4211db54aa53955e9be74ece`, single commit on top of
merge-base `84fa07cd3637d4b86e0201d3c459847e4884bfac`).
Base: `origin/optimal-noisy` (`78b63e2ab30f5c4c8306f2b9040eafc99fdb3d68` at audit time).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Verdict

**FAIL with repairs.** The target adds two Lean modules. `LikelihoodRatioMarkov.lean`
gains `lr_markov_pi_subpmf`, which does **not** build as submitted (induction
type error) and whose `#print axioms` reports `sorryAx`; after a one-line repair
it builds and depends only on `[propext, Classical.choice, Quot.sound]`.
`LeanM3LOPFinite506.lean` adds `lop_second_half_finite`, which does **not**
build as submitted (Decidable-synthesis failures, unknown `ring` tactic, and a
type mismatch between `error_le_sum` and the local budget); its `#print axioms`
also reports `sorryAx`. No `sorry`/`admit`/`axiom` declaration appears in source
text of either file.

## Merge-clean check

`git merge-tree` of target into `origin/optimal-noisy` produced no `CONFLICT`
markers (added files only: `AssemblyP1/LeanM3LOPFinite506.lean`,
`AssemblyP1/LikelihoodRatioMarkov.lean` delta, and `docs/research/leanm3lopfinite-506.md`).
Merge is clean.

## Static source checks (target files)

Scanned both changed Lean files (`AssemblyP1/LeanM3LOPFinite506.lean`,
`AssemblyP1/LikelihoodRatioMarkov.lean`) for actual declarations/tactics:

- No `sorry` tactic, `admit` tactic, or `axiom` declaration.
- `#print axioms` commands present: 1 in `LeanM3LOPFinite506.lean`
  (`lop_second_half_finite`), 3 in `LikelihoodRatioMarkov.lean`
  (`lr_markov`, `lr_markov_pi`, `lr_markov_pi_subpmf`).

Verifier: [scripts/verify-leanm3next-506.py](../../scripts/verify-leanm3next-506.py)
(source-level scan over `AssemblyP1/`).

## Build evidence

Toolchain: `leanprover/lean4:v4.34.0`, Mathlib `v4.34.0` (rev `5ed29652...`),
reused from cached package store; build run in this worktree with
`lake build AssemblyP1.LikelihoodRatioMarkov AssemblyP1.LeanM3LOPFinite506`.

### `LikelihoodRatioMarkov.lean` — `lr_markov_pi_subpmf`

Original target proof fails:

```
error: AssemblyP1/LikelihoodRatioMarkov.lean:122:... Application type mismatch:
  The argument ih has type ... (∑ ω, q ω) ^ n ≤ 1
  but is expected to have type (∑ ω, q ω) ^ n ≤ 1
```

(the induction hypothesis `ih` is a function carrying the `let`-bound hypotheses,
so `le_trans hmul ih` is ill-typed). `#print axioms lr_markov_pi_subpmf` then
reports `[propext, sorryAx, Classical.choice, Quot.sound]`.

Repair (one line): replace the broken induction with

```lean
have hpow : (∑ ω, q ω) ^ n ≤ 1 := pow_le_one₀ hmass hq1
```

using `pow_le_one₀` from `Mathlib.Algebra.Order.GroupWithZero.Basic`
(requires `0 ≤ ∑ q` and `∑ q ≤ 1`, both available as `hmass`/`hq1`).
After this repair the module builds:

```
info: ... 'AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi_subpmf' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

and `lr_markov`, `lr_markov_pi` also depend only on
`[propext, Classical.choice, Quot.sound]`.

### `LeanM3LOPFinite506.lean` — `lop_second_half_finite`

Does not build as submitted. Errors:

```
error: AssemblyP1/LeanM3LOPFinite506.lean:46:10: failed to synthesize instance
  DecidablePred fun ω => badSound F len beats S ω ∨ badComplete F len beats equiv S ω
error: AssemblyP1/LeanM3LOPFinite506.lean:41:23: failed to synthesize instance
  DecidablePred fun g => len g ≤ len S ∧ ¬ equiv g S
error: AssemblyP1/LeanM3LOPFinite506.lean:64:35: unknown tactic   (ring)
error: AssemblyP1/LeanM3LOPFinite506.lean:91:... Application type mismatch
```

(the last: `error_le_sum`'s result does not unify with the local budget term,
because the `F.filter` expressions carry different `Decidable` instances once
`classical` is opened; `#print axioms` reports `sorryAx`).

Partial repairs applied during audit: added `open Classical`, added
`[DecidableRel equiv]`, replaced `by ring` with `rw [mul_one_div]` /
`rw [mul_div_assoc]`, and annotated filters as `(Finset.univ : Finset Ω).filter`.
These clear the first three error classes but the `le_trans`/`htotal`/`hbudget`
composition still fails to unify (instance-level mismatch), so the module still
does not build. The intended one-line proof step
`exact le_trans (le_trans her htotal) hbudget` is not kernel-checked.

## What is proved vs. claimed

- `lr_markov_pi_subpmf` (after repair): finite n-read product Markov bound for
  sub-probability rival laws (`∑ q ≤ 1`). Builds; axioms standard.
- `lop_second_half_finite`: not built; the union-bound combination of
  `error_le_sum` with the per-rival mass hypotheses is not kernel-checked.

No milestone 2/3 completion is claimed. No general lower bound is claimed.

## Recommended next packet

1. Land the `lr_markov_pi_subpmf` repair (replace the broken induction with
   `pow_le_one₀`) as a small PR.
2. Repair `lop_second_half_finite` by making its `Decidable` requirements explicit
   and avoiding the instance-sensitive `F.filter` composition (e.g. prove the
   bad-mass bound via a `calc` that does not rely on definitional equality of
   filter terms), then re-run `#print axioms`.
3. Instantiate both with `tupleLikelihood`/`IsPmf` and the noisy read law, then
   Lemma PC.

## Ledger

- Question: Independently audit the Lean M3 next-step branch
  `research/506-s51-leanm3next-20261226`.
- Result: Merge-clean; no sorry/admit/axiom declarations in source. One of two
  new theorems (`lr_markov_pi_subpmf`) is repairable to a clean build; the other
  (`lop_second_half_finite`) does not build and reports `sorryAx`.
- Epistemic class: Source-level + kernel-build checks reproduced in this worktree
  (Lean toolchain v4.34.0, Mathlib v4.34.0, cached packages). The original
  author's "no sorry/admit/new axiom" claim is contradicted by the build for
  both new theorems.
- Assumptions: target commit `038ded21`, base `origin/optimal-noisy`
  `78b63e2a`, merge-base `84fa07cd`.
- Evidence: build logs `/tmp/opencode/build*.log`; verifier
  [scripts/verify-leanm3next-506.py](../../scripts/verify-leanm3next-506.py).
- Failed approaches: focused `lake build` of the original target fails for both
  modules (details above).
- Recommended next packet: repair `lr_markov_pi_subpmf` (one line) and
  `lop_second_half_finite` (Decidable + composition), then instantiate with the
  noisy read law.
- Branch: `research/506-s51-leanm3nextaudit-20261226`
- Commit: (this audit commit)
