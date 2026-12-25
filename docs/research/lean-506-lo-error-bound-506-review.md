# Independent audit: lean-506-lo-error-bound-506.md (Lean length-ordered error-bound shell; #506)

**Date:** 2026-12-25
**Audit target:** branch `origin/research/506-s51-leantc-20261224` at `2b8ea91a2518cfcd2285c6070956d3931da4ebe8` (commits `93ed6079`, `2b8ea91a`), files `AssemblyP1/LengthOrderedErrorBound.lean`, `AssemblyP1/LengthOrderedRule.lean`, `AssemblyP1.lean`, and [lean-506-lo-error-bound-506.md](lean-506-lo-error-bound-506.md).
**Cited source:** [length-ordered-tournament-506.md](length-ordered-tournament-506.md) Lemma 1 and the union-bound decomposition in the proof of Theorem LO-P; audited in [length-ordered-tournament-506-review.md](length-ordered-tournament-506-review.md).
**Base:** `origin/optimal-noisy` at `9b85b6eb` (already an ancestor of the target branch). The review lives on `research/506-s51-leantcchk-20261224`; `git merge-tree --write-tree origin/optimal-noisy HEAD` is clean.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, exactly `epsilon = 1/20`). This note audits only the abstract combinatorial/union-bound shell; it claims no milestone completion and no new genome result.

## Verdict

| Item | Verdict | Reason |
| --- | --- | --- |
| 1. Statement vs Lemma 1 / LO-P union bound | **PASS** (mathematical statement; with minor abstraction caveats) | The intended statements of `good_imp_truth` and `error_le_sum` match the deterministic shortest-unbeaten rule and the per-rival soundness/completeness union-bound decomposition. The file does not elaborate (item 2), so this is a reading of the source statement, not a kernel-checked theorem. |
| 2. Root build | **FAIL** | `lake build AssemblyP1.LengthOrderedErrorBound` exits 1. `ℝ` is not imported, and even with a real-number import added in a diagnostic copy the proof of `error_le_sum` fails at `Finset.sum_union_inter`. Root `lake build` reported the same failure of `AssemblyP1.LengthOrderedErrorBound`. |
| 3. Axiom check | **FAIL** | No `.olean` is produced for the module, so `#print axioms AssemblyP1.LengthOrderedErrorBound.error_le_sum` fails with `Unknown constant`. The failed elaboration prints `[propext, choice, Quot.sound]` for `good_imp_truth`; the diagnostic copy with `import Mathlib.Data.Real.Basic` prints `[propext, sorryAx, choice, Quot.sound]` for `error_le_sum` because of the remaining proof error. |
| 4. Registration and documentation check | **PASS** | `import AssemblyP1.LengthOrderedErrorBound` is registered at `AssemblyP1.lean:2600`, and `python3 scripts/check-research-docs.py` passes before and after adding this review note. The target note is present and honestly records that its Lean source had not been built or kernel-checked. |

**Overall: FAIL** — the target Lean module does not compile (missing `ℝ` import and an incorrect `Finset.sum_union_inter` proof step), so there is no kernel-checked `error_le_sum` and the required axiom check fails.

## Item 1: statement match

The source (assuming the missing arithmetic/real import is supplied) states the following.

* `LengthOrderedRule.unbeaten F len beats g` means `g ∈ F` and no `g' ∈ F` with `len g ≤ len g'` beats `g`.
* `badSound` is `∃ g' ∈ F, len S ≤ len g' ∧ beats g' S`; its negation is Lemma 1's soundness hypothesis for longer-or-equal rivals.
* `badComplete` is `∃ g ∈ F, len g ≤ len S ∧ ¬ equiv g S ∧ ¬ beats S g`; its negation is Lemma 1's completeness hypothesis for shorter-or-equal rivals not equivalent to `S`.
* `good_imp_truth` assumes `S ∈ F`, both good conditions for a sample `ω`, `g` unbeaten at `ω`, and `g` of minimal length among unbeaten candidates. It concludes `equiv g S`. This is the shortest-unbeaten rule of Lemma 1, with equality/uniqueness up to the abstract `equiv` predicate. The proof invokes the already audited `LengthOrderedRule.equiv_of_unbeaten_minimal`.
* `error_le_sum` assumes a finite sample space `Ω`, nonnegative weights `p : Ω → ℝ`, and a decidable samplewise beat relation. It bounds the total weight of `badSound ∨ badComplete` samples by the sum over `g'` with `len S ≤ len g'` of the `beats g' S` masses, plus the sum over non-equivalent `g` with `len g ≤ len S` of the `¬ beats S g` masses. This is the finite weighted union bound matching the second-half decomposition in Theorem LO-P (conditioned on a fixed first half and candidate set `G`).

Caveats, none of which contradict the intended instantiation by the length-ordered tournament:

1. `equiv` is an arbitrary binary predicate, not required to be reflexive, symmetric or transitive; the theorem concludes `equiv g S` for every minimal-length unbeaten `g`, not literal equality or uniqueness of a shortest representative under a proved equivalence relation. In the intended application `equiv` is rotation equivalence and the candidate set has one representative per rotation class.
2. `beats` is total on all ordered pairs and is not assumed irreflexive; the definitions quantify over all `g' ∈ F`, including `g' = S` or `g' = g`. In the intended tournament the diagonal is false (or unused), so the self terms are harmless; the union-bound inequality itself remains mathematically valid without irreflexivity.
3. The Lean note is only a shell: it does not model the first-half event `S ∈ G` (the `δ/2` part of Theorem LO-P), the `k − 1` rival count, or the concrete per-pair probability bounds. The note says this explicitly ("per-pair statistical estimates abstract as per-pair masses") and does not claim to formalize Theorem LO-P end to end.

No missing hypothesis or stronger-than-stated mathematical claim was found for the intended rotation-equivalence/irreflexive instance.

## Item 2: build failure

Environment: Lean `v4.34.0` pinned by `lean-toolchain`; Mathlib manifest revision `5ed2965256430c3649e86755f9576b54eca72435`; `lake exe cache get` completed successfully before the build attempt.

Command and result:

```
$ lake build AssemblyP1.LengthOrderedErrorBound
...
error: AssemblyP1/LengthOrderedErrorBound.lean:49:81: Unknown identifier `ℝ`
error: AssemblyP1/LengthOrderedErrorBound.lean:51:60: unsolved goals
error: AssemblyP1/LengthOrderedErrorBound.lean:63:32: Unknown identifier `ℝ`
error: AssemblyP1/LengthOrderedErrorBound.lean:67:2: No goals to be solved
error: AssemblyP1/LengthOrderedErrorBound.lean:81:13: Unknown identifier `ℝ`
error: AssemblyP1/LengthOrderedErrorBound.lean:89:80: unsolved goals
error: AssemblyP1/LengthOrderedErrorBound.lean:151:14: Unknown constant `AssemblyP1.LengthOrderedErrorBound.error_le_sum`
Some required targets logged failures:
- AssemblyP1.LengthOrderedErrorBound
error: build failed
```

Exit status: `1`. The root command `lake build` likewise reported `✖ [8928/10129] Building AssemblyP1.LengthOrderedErrorBound (47s)` with the same diagnostics (the root command was stopped after a 900 s timeout while unrelated `AssemblyP1` modules were still compiling; the target module's failure had already been reported).

Diagnostic only (a copy outside the repository, `/tmp/opencode/LengthOrderedErrorBoundWithReal.lean`, with `import Mathlib.Data.Real.Basic` prepended; the target file was not modified): the real-number errors disappear, but the proof still fails at original line 52:

```
error: ...:53:12: Function expected at Finset.sum_union_inter
but this term has type
  ∑ x ∈ ?m.33 ∪ ?m.34, p x + ∑ x ∈ ?m.33 ∩ ?m.34, p x
    = ∑ x ∈ ?m.33, p x + ∑ x ∈ ?m.34, p x
```

The call `Finset.sum_union_inter (f := p) s t` applies an equality theorem to explicit arguments; it needs named/implicit unification (or a direct use of the equality) instead. Thus importing `ℝ` alone is not sufficient to make the target compile.

## Item 3: axiom check

Because `AssemblyP1.LengthOrderedErrorBound` fails to build, no `.olean` is emitted and the requested checks cannot pass:

```
$ #print axioms AssemblyP1.LengthOrderedErrorBound.error_le_sum
error: Unknown constant `AssemblyP1.LengthOrderedErrorBound.error_le_sum`
```

What Lean did print during the failed elaboration of the target file:

```
info: AssemblyP1/LengthOrderedErrorBound.lean:150:0:
  'AssemblyP1.LengthOrderedErrorBound.good_imp_truth' depends on axioms:
  [propext, choice, Quot.sound]
```

No `sorryAx` appears for `good_imp_truth` in that partial output, but the file as a whole is rejected and there is no kernel-checked artifact.

In the diagnostic copy with `import Mathlib.Data.Real.Basic`, `error_le_sum` elaborates only with an error-recovered sorry and prints:

```
'AssemblyP1.LengthOrderedErrorBound.good_imp_truth' depends on axioms:
  [propext, choice, Quot.sound]
'AssemblyP1.LengthOrderedErrorBound.error_le_sum' depends on axioms:
  [propext, sorryAx, choice, Quot.sound]
```

So even the best-case source fix still needs the `Finset.sum_union_inter` proof error repaired before the required no-`sorryAx` check can succeed. Neither target file contains a source-level `sorry`, `admit`, or `axiom` declaration; the `sorryAx` above is error recovery from the failed proof.

## Item 4: registration and documentation

* `AssemblyP1.lean:2600` contains `import AssemblyP1.LengthOrderedErrorBound`.
* `python3 scripts/check-research-docs.py` prints `research documentation integrity checks passed` and exits `0` (checked on the target branch and again after adding this review note).
* The target note [lean-506-lo-error-bound-506.md](lean-506-lo-error-bound-506.md) exists and accurately states that its Lean source was not kernel-checked; its status is consistent with the build failure found here. Its description of the intended statements is accurate, but its claim that the file implements a working Lean proof is not supported until items 2 and 3 are repaired.

## Ledger

**Question.** Do the Lean statements in `AssemblyP1/LengthOrderedErrorBound.lean` faithfully match Lemma 1 and the union-bound shape of Theorem LO-P of [length-ordered-tournament-506.md](length-ordered-tournament-506.md), and does the target branch build, pass the axiom check, register the module, and pass the documentation checker?

**Result.** FAIL overall. Item 1 statement reading PASS with minor abstraction caveats; item 2 build FAIL (missing `ℝ` import plus `Finset.sum_union_inter` application error); item 3 axiom check FAIL (no `.olean`, `error_le_sum` unknown; diagnostic patched copy exposes `sorryAx`); item 4 registration and docs check PASS.

**Epistemic class.** Independent audit with an actual Lean/Mathlib build attempt in a fresh worktree owned by this review branch. Statement-match findings are textual/mathematical; build and axiom findings are command outputs from Lean 4.34.0/Mathlib. No target file was edited.

**Assumptions.** Finite sample space `Ω`, finite candidate set `F`, nonnegative weights `p`, decidable samplewise `beats`; intended `equiv` is rotation equivalence and the diagonal of `beats` is false. Mathlib cache was obtained via `lake exe cache get`; `lake build` was run with CPU affinity limited to 4 cores and stopped after 900 s while unrelated modules were still compiling.

**Evidence.** Target branch `origin/research/506-s51-leantc-20261224` at `2b8ea91a`; `lake build AssemblyP1.LengthOrderedErrorBound` exit 1 with the quoted errors; root `lake build` reported `✖ [8928/10129] Building AssemblyP1.LengthOrderedErrorBound`; diagnostic `/tmp/opencode/LengthOrderedErrorBoundWithReal.lean` showed the remaining `Finset.sum_union_inter` error and `sorryAx`; `AssemblyP1.lean:2600` registration; `python3 scripts/check-research-docs.py` exit 0; `git merge-tree --write-tree origin/optimal-noisy HEAD` clean.

**Failed approaches.** Not applicable to the audit itself; the attempted build did not progress past the target module errors. The diagnostic import-only hypothesis failed because a second proof error remains.

**Recommended next packet.** Repair the target Lean shell by adding the required real-number import (e.g. `Mathlib.Data.Real.Basic` or the current Mathlib real API), fixing the `Finset.sum_union_inter` invocation, rerunning `lake build AssemblyP1.LengthOrderedErrorBound` and the root build, and confirming `#print axioms` for both theorems shows only standard Lean axioms and no `sorryAx`. This is a repair packet, not milestone 2/3 completion.

**Branch and commit.** `research/506-s51-leantcchk-20261224`, commit containing this review note (signed; push verified by `git ls-remote`).
