# Lean M3: LO-P finite product-soundness discharge (#506)

Status: kernel-checked Lean support packet (small exact proof step). Not a
milestone-2/3 completion claim. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Lean module

- `AssemblyP1/LeanM3LOPFinite506.lean` (extended): added `prodBeats`,
  `soundness_mass_of_subpmf`, and `lop_second_half_finite_product_sound`.

## What is proved

`prodBeats qLaw Q n y g1 g2` is the product-likelihood ratio beat relation on
`n` independent reads: `Q * ∏ qLaw(g2, y_i) ≤ ∏ qLaw(g1, y_i)`.

`soundness_mass_of_subpmf` discharges one LO-P soundness hypothesis by
`AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi_subpmf`: for a true pmf
`qLaw S` and a rival sub-pmf `qLaw g'`, the product mass of samples where
`g'` beats `S` by ratio `Q` is at most `1/Q`.

`lop_second_half_finite_product_sound` combines this with
`lop_second_half_finite`: for product read laws on a finite read space, the
soundness side is discharged by Markov, leaving only the per-rival
completeness hypotheses and the budget inequality. This is the abstract
product-read instantiation of the LO-P finite second-half bound
([lo-p-markov-union-506.md](lo-p-markov-union-506.md) §2-4); it does not yet
instantiate the noisy DNA read model.

## What is not claimed

- No instantiation with the noisy DNA read model (`tupleLikelihood`/`IsPmf`).
- No completeness/Chernoff discharge.
- No milestone 2 or milestone 3 completion.
- No fast (`O(nL)`) version.

## Build / axiom check

Targeted Lean build (dependency chain compiled with `lean` against cached
Mathlib oleans from a local built worktree; no full `lake build`):

```
#print axioms AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite
#print axioms AssemblyP1.LeanM3LOPFinite506.soundness_mass_of_subpmf
#print axioms AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite_product_sound
```

All three depend only on `[propext, Classical.choice, Quot.sound]` (no
`sorryAx`, no new axiom).

## Ledger

- Question: extend the finite LO-P combination by one small proved lemma
  discharging the product-read soundness side.
- Result: added `prodBeats`, `soundness_mass_of_subpmf`, and
  `lop_second_half_finite_product_sound`; target module compiles.
- Epistemic class: kernel-checked Lean theorem (targeted module build).
- Assumptions: finite read space; candidate read laws nonnegative; truth is a
  pmf; rivals are sub-pmfs; completeness and budget hypotheses supplied by
  caller.
- Evidence: `lean` target-module compilation and `#print axioms` output above.
- Failed approaches: `lake exe cache get` failed in this worktree
  (`leantar` missing in toolchain cache command path); direct `lean`
  compilation against a local cached Mathlib build succeeded.
- Recommended next packet: instantiate `qLaw` with the noisy DNA read model
  (`tupleLikelihood`/`IsPmf`) and discharge the completeness side (Chernoff /
  Lemma 2(b,c)) for the concrete LO-P theorem.
