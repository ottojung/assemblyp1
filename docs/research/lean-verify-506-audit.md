# Audit: independent Lean axiom-verification note (`lean-verify-506-review.md`, #506)

**Audit target:** `docs/research/lean-verify-506-review.md` and
`PACKET-506-s51-leanverify-20261225-ledger.md` on branch
`origin/research/506-s51-leanverify-20261225` at commit
`a632a2ef195d21cfacb06aef5b2f092a601548f8` (S51, 2026-12-25).
**Named base in note:** `origin/optimal-noisy` (current base at audit time:
`472819d8f7...`, "Integrate contest-residuals-beyond audit PASS (2ca53181) (merge 574)").
**Audit branch:** `research/506-s51-leanverifyaudit-20261226` (based on `origin/optimal-noisy`).

Scope: audit the note/ledger claims only. No target files were fixed in place;
repairs are stated below. No merge performed. No milestone-3 completion claim.

## Verdict

**PASS with repairs (reporting / reproducibility).**

The core source-level claims that can be checked in this worktree are
supported: the named Lean modules contain no `sorry`/`admit`/`axiom`
declaration and no `sorryAx`/`unsafe`/`extern`/`implemented_by`/`native_decide`;
the claimed `#print axioms` endpoint declarations are present; theorem/def
names and counts match; and the root registration/import placement matches on
both the target commit and current `origin/optimal-noisy`. The note's stronger
"kernel-checked (fresh elaboration + scratch oleans + targeted lake build)"
claim was **not reproducible** in this clean worktree because no `.lake/`
artifacts/oleans were present and `lake exe cache get` timed out (see
evidence). The note/ledger also contain minor stale/inaccurate metadata.

## Itemized findings

### 1. Target/base identity and merge-cleanliness (FAIL as metadata / PASS as scope note)

- Target branch tip: `a632a2ef195d21cfacb06aef5b2f092a601548f8` ("Verify #print axioms for optimal-noisy: LengthOrderedRule and Noisy5 modules, add review and ledger").
- Merge base with current `origin/optimal-noisy`: `1fe7df289af01c2c2b0d46d46eebb945dc9a5028`.
- `origin/optimal-noisy` is 14 commits ahead of the merge base; the target branch is 1 commit ahead of the merge base (i.e. behind current `origin/optimal-noisy`). No merge performed.
- The note/ledger say "Branch ... is up to date with origin/optimal-noisy" / base commit 1fe7df28 context; this was stale relative to current `origin/optimal-noisy` at audit time. The ledger's `Commit: 1fe7df28` is the base merge commit, not the note commit (a632a2ef) — misleading.

### 2. Module identity on named base (PASS)

Commands:
- `git diff --name-only origin/optimal-noisy..origin/research/506-s51-leanverify-20261225 -- AssemblyP1/Noisy5ChannelAlgebra.lean AssemblyP1/Noisy5AdjacentLower.lean AssemblyP1/LengthOrderedRule.lean AssemblyP1.lean` → no output.
- `git ls-tree -r --name-only origin/optimal-noisy -- AssemblyP1/Noisy5AdjacentLower.lean AssemblyP1/Noisy5ChannelAlgebra.lean AssemblyP1/LengthOrderedRule.lean` → all three present.
- Same files present at `a632a2ef`.

Conclusion: the audited source files are identical on the target commit and current `origin/optimal-noisy`; source-level claims apply to the named base.

### 3. No sorry/admit/axiom/sorryAx/unsafe escape hatches (PASS, source-level)

Commands (exit 0 / no matches):
- `rg -n "sorry|admit|\baxiom\b" AssemblyP1/Noisy5ChannelAlgebra.lean AssemblyP1/Noisy5AdjacentLower.lean AssemblyP1/LengthOrderedRule.lean` → no output.
- `rg -n "#\[|sorryAx|native_decide|implemented_by|extern\b|unsafe\b" AssemblyP1/Noisy5ChannelAlgebra.lean AssemblyP1/Noisy5AdjacentLower.lean AssemblyP1/LengthOrderedRule.lean` → no output.

Conclusion: no `sorry`, `admit`, `axiom` declaration, `sorryAx`, `native_decide`, `implemented_by`, `extern`, or `unsafe` found in the three files. The only `axioms` token is in `#print axioms` commands, as claimed.

### 4. `#print axioms` endpoint declarations / theorem counts (PASS, source-level)

Source inspection (`rg -n "^(theorem|lemma|def|axiom|#print axioms|sorry|admit\b)" ...`):

- `AssemblyP1/Noisy5ChannelAlgebra.lean` (178 lines): 16 theorems + 5 defs (K5, M5, chanExp5, debias5, readK5); 6 `#print axioms` endpoints: `K5_mul_M5`, `M5_mul_K5`, `chanExp5_debias`, `chanExp5_debias_sq`, `read_debias_unbiased`, `read_debias_second_moment`. Matches note.
- `AssemblyP1/Noisy5AdjacentLower.lean` (674 lines): 25 theorems + 1 def (`Feasible5`); 4 `#print axioms` endpoints: `noisy5_adjacent_kl`, `testing_lower_of_divergence_le`, `noisy5_randomized_minimax_lower`, `Nstar5_lower`. Matches note ("41 theorems (16 + 25)").
- `AssemblyP1/LengthOrderedRule.lean` (48 lines): 2 theorems + 1 def (`unbeaten`); 2 `#print axioms` endpoints for `shortest_unbeaten_eq_truth` and `equiv_of_unbeaten_minimal` (fully qualified). Matches note.

This confirms the declarations exist; it does **not** by itself confirm the elaborated axiom reports were run in this environment (see finding 6).

### 5. Root registration (PASS, with minor wording nit)

Commands / evidence:
- `rg -n "Noisy5|CleanRAMResults|LengthOrderedRule" AssemblyP1.lean | head` shows line 1 `import AssemblyP1.CleanRAMResults`, line 2 `import AssemblyP1.Noisy5ChannelAlgebra`, line 3 `import AssemblyP1.Noisy5AdjacentLower` (same at `a632a2ef` and current base).
- Root `#print axioms` for these two modules: lines 1512-1515 are `K5_mul_M5`, `chanExp5_debias_sq`, `noisy5_adjacent_kl`, `Nstar5_lower` (four names). The note's "four root `#print axioms ...Noisy5...` names" is accurate for these two modules but slightly ambiguous because `AssemblyP1.lean` contains many other Noisy5 `#print axioms` lines for later modules.

No repair needed in code; note wording could be tightened.

### 6. Build / kernel-check reproduction (NOT REPRODUCED in this worktree)

Environment checks:
- `ps -ef | grep -i '[l]ake\|[l]ean'` → no running Lean/lake processes.
- `ls .lake/` → absent. `ls .lake/build/lib/lean/AssemblyP1/Noisy5ChannelAlgebra.olean ... Noisy5AdjacentLower.olean ... LengthOrderedRule.olean` → absent.

Attempted command:
- `lake exe cache get` (cwd: worktree root) — timed out after 120s, exit 143 (SIGTERM), no output captured before tail. No conflicting Lean build was started; cache download did not complete within the timeout.

Consequence: the note's claims
- `lake build --no-build AssemblyP1.Noisy5ChannelAlgebra AssemblyP1.Noisy5AdjacentLower` exit 0,
- `lake env lean AssemblyP1/Noisy5ChannelAlgebra.lean` / `Noisy5AdjacentLower.lean` exit 0 with no warnings/errors,
- scratch-file axiom sweep over all 41 theorems exiting 0 with reports subset of `{propext, Classical.choice, Quot.sound}`

were not independently reproduced here. This is an environment limitation (clean worktree, no oleans/cache available within timeout), not counterevidence. The static checks are consistent with the claims. The epistemic label "Kernel-checked (fresh elaboration + scratch oleans + targeted lake build)" should be read as the original author's claim; this audit can only support a source-level confirmation.

### 7. Scope / claim discipline (PASS)

- The note and ledger both state "No milestone 3 completion claimed."
- The note keeps 5%/`ε=1/20` scope and does not claim a general lower bound or milestone completion.
- Faithfulness statements inspected against source are plausible: `noisy5Law` is defined as `noisyLaw (1 / 20) S L` (definitional specialization); `K5_cast_real` uses `baseChannel (1 / 20)`; `Feasible5` uses `CleanBoundaryL.InClass` and `noisy5Law` and mirrors the clean feasibility shape; `Nstar5` is conditional on existence `h : ∃ n, Feasible5 B L n δ`; lower-bound theorems require `L < B` and `2 ≤ L`. This is source-consistency evidence only, not a proof audit.

## Required repairs (for the target note/ledger, not applied in place)

1. Record the actual note commit (`a632a2ef`) distinctly from the base commit (`1fe7df28`); do not label the base as "Commit" for the verification note.
2. Update merge-cleanliness status: target branch is now behind current `origin/optimal-noisy` (base 1fe7df28, current 472819d8 at audit time). State explicitly whether the module sources are unchanged on the named base (they are).
3. Qualify build/kernel-check claims as not reproducible from a clean worktree without cached oleans / completed `lake exe cache get`; include exact command outputs or artifact provenance for the scratch sweep and `lake build --no-build`/`lake env lean` runs.
4. Tighten "four root #print axioms ...Noisy5..." to name the four root lines (1512-1515) or to say "four root #print axioms for these two modules".
5. Keep "No milestone 3 completion claimed" (already present).

## Audit ledger

- Question: Independently audit the Lean axiom-verification note (`docs/research/lean-verify-506-review.md`) and packet ledger (`PACKET-506-s51-leanverify-20261225-ledger.md`) on `origin/research/506-s51-leanverify-20261225` at `a632a2ef` (#506, M3 support / audit-first): verify reported `#print axioms` claims against the named base modules, check no sorry/admit/new axiom overstatement, report merge-cleanliness, and confirm no milestone-3 completion claim beyond what was verified.
- Result: PASS with repairs (reporting/reproducibility). Source-level claims are supported for the three named modules on both the target commit and current `origin/optimal-noisy` (same source). Kernel/build claims were not reproducible in this clean worktree (no `.lake`, no oleans; `lake exe cache get` timed out after 120s, exit 143; no Lean/lake process running). Target branch is behind current `origin/optimal-noisy` (merge base 1fe7df28, optimal-noisy 472819d8, target tip a632a2ef). No milestone-3 completion claim found.
- Epistemic class: source-text/static audit. This audit does **not** provide fresh kernel-checked Lean elaboration of the target modules because build artifacts/cache were unavailable in the worktree.
- Assumptions: Audit read target files from commit `a632a2ef` and compared named module sources against current `origin/optimal-noisy` worktree (`472819d8`). `HANDOVER.md` was requested by the packet but is not present in this worktree (`find . -maxdepth 3 -name 'HANDOVER*'` -> none); `docs/research/joint-input-linear-goal-506.md` was read. No Lean build was started; no merges were performed. Scope lock from `docs/research/joint-input-linear-goal-506.md` applies (exactly ε=1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL)).
- Evidence: `git show --name-only a632a2ef`; `git show a632a2ef:docs/research/lean-verify-506-review.md`; `git show a632a2ef:PACKET-506-s51-leanverify-20261225-ledger.md`; `git merge-base origin/optimal-noisy origin/research/506-s51-leanverify-20261225` -> 1fe7df28; `git rev-parse --short origin/optimal-noisy origin/research/506-s51-leanverify-20261225` -> 472819d8 / a632a2ef; `git diff --name-only origin/optimal-noisy..origin/research/506-s51-leanverify-20261225 -- AssemblyP1/Noisy5ChannelAlgebra.lean AssemblyP1/Noisy5AdjacentLower.lean AssemblyP1/LengthOrderedRule.lean AssemblyP1.lean` (no diff); `rg -n "sorry|admit|\baxiom\b" ...` (no matches); `rg -n "#\[|sorryAx|native_decide|implemented_by|extern\b|unsafe\b" ...` (no matches); `rg -n "^(theorem|lemma|def|axiom|#print axioms|sorry|admit\b)"` on the three modules (counts/names matched); `rg -n "Noisy5|CleanRAMResults|LengthOrderedRule"` and root `#print axioms` lines in `AssemblyP1.lean`; source inspection of `noisy5Law`/`Feasible5`/`Nstar5`; `ps -ef | grep -i '[l]ake\|[l]ean'` (none); `ls .lake/` and olean paths (absent); `lake exe cache get` timed out after 120s, exit 143.
- Failed approaches: None. Reproduction of kernel/build checks was blocked by missing `.lake`/oleans and a 120s `lake exe cache get` timeout in this clean worktree; no conflicting Lean build was started.
- Recommended next packet: If a kernel-checked audit is required, rerun on a worktree with Mathlib cache/oleans available (or after successful `lake exe cache get`) and capture exact `lake build --no-build` / `lake env lean` / scratch-sweep command outputs for the two Noisy5 modules; then patch the target note/ledger metadata (base vs note commit, stale up-to-date claim, root-print wording) on a fresh branch based on current `origin/optimal-noisy`.
- Branch/commit: `research/506-s51-leanverifyaudit-20261226` / (this audit commit; see git log).
