# Independent audit: leantcfix (LO error-bound Lean shell repair; #506)

**Date:** 2026-12-25
**Audit target:** `origin/research/506-s51-leantcfix-20261225` at `6297a4b5e6ad6575dcdfb99f309a965f1310566d` ("Repair LO error-bound Lean shell import and union-bound proof"), audited in worktree branch `research/506-s51-leantcfixchk-20261225` (based on the target, with `origin/optimal-noisy` merged in: merge commit `e1f7a2e5d`; `git merge-base --is-ancestor origin/optimal-noisy HEAD` true).
**Cited sources:** [length-ordered-tournament-506.md](length-ordered-tournament-506.md) Lemma 1 and the union-bound decomposition in the proof of Theorem LO-P (audited in [length-ordered-tournament-506-review.md](length-ordered-tournament-506-review.md)); [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) scope lock (#506, exactly `epsilon = 1/20`).
**Prior FAIL review:** `docs/research/lean-506-lo-error-bound-506-review.md` on `origin/research/506-s51-leantcchk-20261224` (missing `ℝ` import; malformed `Finset.sum_union_inter` proof step; no `.olean` / no axiom check).
**Scope:** audit of the repaired Lean shell only. No milestone-2/3 completion claim, no new genome result, no other noise rate.

## Item 1 — Statement matches Lemma 1 / LO-P union-bound shape

**PASS.**

Source read: `AssemblyP1/LengthOrderedErrorBound.lean` and `AssemblyP1/LengthOrderedRule.lean` (at 6297a4b5), and Lemma 1 / Theorem LO-P proof in [length-ordered-tournament-506.md](length-ordered-tournament-506.md).

- `LengthOrderedRule.unbeaten F len beats g := g ∈ F ∧ ∀ g' ∈ F, len g ≤ len g' → ¬ beats g' g` matches "no longer-or-equal candidate beats it" and requires membership, as in Lemma 1.
- `good_imp_truth` assumes `S ∈ F`, soundness (`¬ badSound ...` = no longer-or-equal rival beats `S`), completeness (`¬ badComplete ...` = no shorter-or-equal non-equivalent rival is unbeaten by `S`), and that `g` is unbeaten and length-minimal among unbeaten candidates; it concludes `equiv g S` by applying `LengthOrderedRule.equiv_of_unbeaten_minimal`. This is exactly the Lemma 1 shortest-unbeaten core (equality/uniqueness up to the abstract `equiv` predicate), with the completeness hypothesis in the contrapositive form used by the rule.
- `error_le_sum` bounds the weight of `badSound ∨ badComplete` samples by a sum of per-pair soundness masses over `F.filter (fun g' => len S ≤ len g')` of `beats ω g' S`, plus per-pair completeness masses over `F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S)` of `¬ beats ω S g`. This matches the Theorem LO-P union-bound decomposition (soundness events for longer-or-equal rivals, completeness events for shorter-or-equal non-equivalent rivals), as a finite weighted `Finset.biUnion`/subset-sum argument.
- Hypotheses are explicit: finite sample space `[Fintype Ω]`, finite candidate set `Finset α`, nonnegative weights `p` (`∀ ω, 0 ≤ p ω`), and decidable samplewise `beats` where needed by filtering. No missing hypothesis or semantic mismatch was found for the intended instantiation (rotation-equivalence `equiv`, irreflexive/diagonal-false contest on the used pairs).

Caveats (unchanged from the prior review; not statement mismatches): `equiv` is an abstract binary predicate (not assumed reflexive/symmetric/transitive), so the conclusion is `equiv g S` rather than literal equality; `beats` is total on pairs but only guarded by length comparisons (diagonal/extra terms are harmless and only make the union bound looser when present with nonnegative weight); the shell does not model the first-half `S ∈ G` event, the `k-1` rival count, or concrete per-pair probability values. The note states these limits.

## Item 2 — Module build succeeds

**PASS** (module build; root build not run).

Command (from worktree, Mathlib cache present via `lake exe cache get` which completed successfully: "Decompressing 8376 already-cached file(s) ... Completed successfully in 566899 ms"):

```
LEAN_NUM_THREADS=2 lake build AssemblyP1.LengthOrderedErrorBound
```

Result: `Build completed successfully (904 jobs).` Relevant output:

```
ℹ [903/904] Built AssemblyP1.LengthOrderedRule (166s)
info: AssemblyP1/LengthOrderedRule.lean:47:0: 'AssemblyP1.LengthOrderedRule.shortest_unbeaten_eq_truth' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AssemblyP1/LengthOrderedRule.lean:48:0: 'AssemblyP1.LengthOrderedRule.equiv_of_unbeaten_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [904/904] Built AssemblyP1.LengthOrderedErrorBound (45s)
info: AssemblyP1/LengthOrderedErrorBound.lean:152:0: 'AssemblyP1.LengthOrderedErrorBound.good_imp_truth' depends on axioms: [propext, choice, Quot.sound]
info: AssemblyP1/LengthOrderedErrorBound.lean:153:0: 'AssemblyP1.LengthOrderedErrorBound.error_le_sum' depends on axioms: [propext, choice, Quot.sound]
Build completed successfully (904 jobs).
```

Root `lake build` was not run (it is heavy on this shared machine; the packet allows module build as sufficient).

## Item 3 — `#print axioms` clean

**PASS.**

Exact output (from the same module build, which executes the `#print axioms` lines at the end of `AssemblyP1/LengthOrderedErrorBound.lean`):

```
info: AssemblyP1/LengthOrderedErrorBound.lean:152:0: 'AssemblyP1.LengthOrderedErrorBound.good_imp_truth' depends on axioms: [propext, choice, Quot.sound]
info: AssemblyP1/LengthOrderedErrorBound.lean:153:0: 'AssemblyP1.LengthOrderedErrorBound.error_le_sum' depends on axioms: [propext, choice, Quot.sound]
```

No `sorryAx`. No nonstandard project axiom (only standard Lean axioms `propext`, `choice`/`Classical.choice`, `Quot.sound`).

## Item 4 — Module registered in AssemblyP1.lean; docs check passes

**FAIL (registration missing) / PASS (docs check).**

- `AssemblyP1.lean` does **not** contain `import AssemblyP1.LengthOrderedErrorBound` (and also contains no `LengthOrderedRule` import). `git show 6297a4b5e6ad6575dcdfb99f309a965f1310566d:AssemblyP1.lean | grep LengthOrderedErrorBound` is empty; the current merged branch likewise has no such import. The fix commit touched only `AssemblyP1/LengthOrderedErrorBound.lean` and `docs/research/lean-506-lo-error-bound-506.md`, so it did not add the registration (the earlier broken leantc branch's review noted registration at `AssemblyP1.lean:2600`, but this fix branch was not based on that branch).
- `python3 scripts/check-research-docs.py` passes: `research documentation integrity checks passed`.

Because the module is not registered in `AssemblyP1.lean`, a root `lake build` would not build it by default; the module build in item 2 was performed by explicit target.

## Merge-tree check

`git merge-tree --write-tree origin/optimal-noisy HEAD` returned a clean tree id (`4db1c9de99522b33ccea6037e249c3033536564b`) with no conflict markers.

## Overall: FAIL

Items 1–3 pass (statement matches the Lemma 1 / LO-P union-bound shell; module builds; axioms clean with no `sorryAx`). Item 4 fails because `AssemblyP1.LengthOrderedErrorBound` is not registered in `AssemblyP1.lean` (docs check itself passes). The compile/axiom repair is real, but the packet's registration requirement is not met on the target branch.
