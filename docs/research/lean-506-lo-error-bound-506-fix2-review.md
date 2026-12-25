# Independent audit: leantcfix2 (LO error-bound Lean shell registration; #506)

**Date:** 2026-12-25
**Audit target:** `origin/research/506-s51-leantcfix2-20261225` at `ea3c4be44e7b64dfd48d2cf8980995d9eb62cbd0` ("Register LengthOrderedErrorBound in root imports"), audited in worktree branch `research/506-s51-leantcfix2chk-20261225` (based on the target; `origin/optimal-noisy` is an ancestor of HEAD, so no merge was needed).
**Scope:** narrow registration-fix audit as requested (items 1-4 below). No milestone-2/3 completion claim, no new genome result, no other noise rate.
**Context:** the target commit changes only `AssemblyP1.lean` relative to `6297a4b5e6ad6575dcdfb99f309a965f1310566d` (the previously audited fix); `AssemblyP1/LengthOrderedErrorBound.lean` is identical to that audited commit. Prior audit: `docs/research/lean-506-lo-error-bound-506-fix-review.md` on `origin/research/506-s51-leantcfixchk-20261225` (PASS on items 1-3, FAIL on registration).

## Item 1 — `import AssemblyP1.LengthOrderedErrorBound` present in AssemblyP1.lean (and no duplicate/bad placement)

**PASS.**

`AssemblyP1.lean` contains exactly one occurrence of `LengthOrderedErrorBound` (confirmed by Python scan of the file): line 122 is `import AssemblyP1.LengthOrderedErrorBound`, placed immediately after `import AssemblyP1.LengthOrderedRule` (line 121) in the root import block. No duplicate import exists elsewhere in the file (total 2601 lines; the last non-empty lines are `#print axioms` for the Noisy5BLGuard* capstone, not an import).

Evidence (lines 121-123 of `AssemblyP1.lean`):
```
import AssemblyP1.LengthOrderedRule
import AssemblyP1.LengthOrderedErrorBound
import AssemblyP1.Issue94Step5NoChord
```

## Item 2 — Module build succeeds

**PASS.**

Command (in worktree, Mathlib cache obtained via `lake exe cache get`; `LEAN_NUM_THREADS=2`, single lake process, foreground):

```
LEAN_NUM_THREADS=2 lake build AssemblyP1.LengthOrderedErrorBound
```

Result: `Build completed successfully (904 jobs).`

Relevant build output:
```
ℹ [903/904] Built AssemblyP1.LengthOrderedRule (101s)
info: AssemblyP1/LengthOrderedRule.lean:47:0: 'AssemblyP1.LengthOrderedRule.shortest_unbeaten_eq_truth' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AssemblyP1/LengthOrderedRule.lean:48:0: 'AssemblyP1.LengthOrderedRule.equiv_of_unbeaten_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [904/904] Built AssemblyP1.LengthOrderedErrorBound (30s)
info: AssemblyP1/LengthOrderedErrorBound.lean:152:0: 'AssemblyP1.LengthOrderedErrorBound.good_imp_truth' depends on axioms: [propext, choice, Quot.sound]
info: AssemblyP1/LengthOrderedErrorBound.lean:153:0: 'AssemblyP1.LengthOrderedErrorBound.error_le_sum' depends on axioms: [propext, choice, Quot.sound]
Build completed successfully (904 jobs).
```

## Item 3 — `#print axioms` for the two main theorems shows no `sorryAx` and no nonstandard axiom (exact output)

**PASS.**

The two main theorems in `AssemblyP1/LengthOrderedErrorBound.lean` are `AssemblyP1.LengthOrderedErrorBound.good_imp_truth` and `AssemblyP1.LengthOrderedErrorBound.error_le_sum` (the module's only non-private theorems; it also contains two private helper lemmas and ends with `#print axioms` for these two theorems).

Exact `#print axioms` output (from the module build above):
```
info: AssemblyP1/LengthOrderedErrorBound.lean:152:0: 'AssemblyP1.LengthOrderedErrorBound.good_imp_truth' depends on axioms: [propext, choice, Quot.sound]
info: AssemblyP1/LengthOrderedErrorBound.lean:153:0: 'AssemblyP1.LengthOrderedErrorBound.error_le_sum' depends on axioms: [propext, choice, Quot.sound]
```

No `sorryAx`. No nonstandard/project axiom. The only axioms are standard Lean axioms (`propext`, `choice`/`Classical.choice`, `Quot.sound`).

## Item 4 — `python3 scripts/check-research-docs.py` passes. Merge-tree clean into origin/optimal-noisy.

**PASS.**

`python3 scripts/check-research-docs.py` output:
```
research documentation integrity checks passed
```

Merge-tree check:
```
git merge-tree --write-tree origin/optimal-noisy HEAD
```
returned tree `f1981240dead4257705d98c5e96bb5b6590b27cc` with no conflict markers/output (clean merge into `origin/optimal-noisy`). `origin/optimal-noisy` (`42501c0d640e403a589d3dbc3e8ed3b7a86e8c0b`) is already an ancestor of the target commit, so no merge of optimal-noisy into the audit branch was needed.

## Overall: PASS
