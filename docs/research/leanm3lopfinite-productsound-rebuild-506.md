# Lean M3: independent rebuild/verification of LO-P product-soundness discharge (#506)

Status: independent rebuild packet (`research/506-s51-m3lopcombinerebuild-20261227`).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only).

## What was rebuilt

Recreated the exact 3-file change of commit `6ff09d81` ("Add LO-P product-read
soundness discharge lemma") on a worktree based on current `origin/optimal-noisy`
(tip `fadd9b7f`). No newer files were deleted; cherry-pick was patch-clean.

Files:
- `AssemblyP1/LeanM3LOPFinite506.lean` (extended with `prodBeats`,
  `soundness_mass_of_subpmf`, `lop_second_half_finite_product_sound`)
- `docs/research/leanm3lopfinite-productsound-506.md`
- `PACKET-506-s51-m3lopcombine-20261226-ledger.md`

## Independent build

Targeted Lean compilation against the downloaded Mathlib cache (shared package
cache under `.lake/packages`), compiling the local dependency chain directly:

1. `AssemblyP1/LengthOrderedRule.lean` -> `/tmp/opencode/leanout/AssemblyP1/LengthOrderedRule.olean`
2. `AssemblyP1/LengthOrderedErrorBound.lean` -> `.../LengthOrderedErrorBound.olean`
3. `AssemblyP1/LikelihoodRatioMarkov.lean` -> `.../LikelihoodRatioMarkov.olean`
4. `AssemblyP1/LeanM3LOPFinite506.lean` -> `.../LeanM3LOPFinite506.olean`

All four compiled successfully. The target module produced one non-blocking
linter warning (`Variable name hk is not explicitly referenced` in
`lop_second_half_finite`); no errors.

## No sorry/admit/axiom

`grep` over the changed Lean file for `sorry`/`admit`/`axiom` found only the
docstring mention on line 17 and the `#print axioms` commands. No `sorry`,
`admit`, or `axiom` declarations were introduced.

## `#print axioms` output

```
'AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.LeanM3LOPFinite506.soundness_mass_of_subpmf' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite_product_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Docs check

`python3 scripts/check-research-docs.py` passed.

## What is not claimed

- No instantiation with the noisy DNA read model.
- No completeness/Chernoff discharge.
- No milestone 2 or milestone 3 completion.
- No O(nL) runtime claim.
- No other noise rates, no general lower bounds.