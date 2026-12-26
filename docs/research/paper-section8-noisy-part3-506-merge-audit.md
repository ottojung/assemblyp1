# Paper Section 8 noisy part 3 (506) — merge-readiness audit

**Date:** 2026-12-26
**Reviewer packet:** `research/506-s51-papersec8part3mergeaudit-20261226` (own worktree `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/papersec8part3mergeaudit`, based on `origin/optimal-noisy` = `96b0e97d081855db2d9ca5c7b4bb3b65c5e71e57`).
**Targets (read-only):**
- repair: `origin/research/506-s51-papersec8part3repair-20261226` at `f6efeff2ca947971076fdaa961ea46f8d91d1ad6` ("Repair paper Section 8 noisy part 3 hygiene (audit #506)"), based on `54d3c4b5` (behind optimal-noisy).
- audit: `origin/research/506-s51-papersec8part3repairaudit-20261226` at `715762fb79bf438eaa8ad57ee5c7b5e2b208629e` ("Audit repair of 506 paper Section 8 noisy part 3"), PASS, based on `472819d8`.

**Scope lock (not relaxed):** exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths, unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of length `L`, estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates; no general lower bound; no unproved milestone completion.

## Verdict

**PASS (merge-ready).** The repair applies the original audit's two hygiene repairs and the audit note records PASS; the cited verifiers pass on the repair content; both target branches merge cleanly into current `origin/optimal-noisy` (`96b0e97d`). No scope/math overclaim was found in the inspected repair content.

## Checks performed

1. **Target identity / base.**
   - `git log --oneline -1 origin/research/506-s51-papersec8part3repair-20261226` -> `f6efeff2 Repair paper Section 8 noisy part 3 hygiene (audit #506)`.
   - `git log --oneline -1 origin/research/506-s51-papersec8part3repairaudit-20261226` -> `715762fb Audit repair of 506 paper Section 8 noisy part 3`.
   - `git merge-base origin/optimal-noisy origin/research/506-s51-papersec8part3repair-20261226` -> `1fe7df289af01c2c2b0d46d46eebb945dc9a5028` (repair is behind optimal-noisy, as reported).
   - `git merge-base origin/optimal-noisy origin/research/506-s51-papersec8part3repairaudit-20261226` -> `472819d824b443a33eefdb89850d4309bb72e60c` (audit is behind optimal-noisy).

2. **Merge-cleanliness against `origin/optimal-noisy` (`96b0e97d`).** (no merge performed; simulation only)
   - `git merge-tree $(git merge-base origin/optimal-noisy origin/research/506-s51-papersec8part3repair-20261226) origin/optimal-noisy origin/research/506-s51-papersec8part3repair-20261226` produced no `<<<<<<<` / `=======` / `>>>>>>>` conflict markers (exit 0).
   - Real merge simulation in a detached temp worktree of `origin/optimal-noisy`: `git merge --no-commit --no-ff origin/research/506-s51-papersec8part3repair-20261226` -> `Automatic merge went well; stopped before committing as requested` (exit 0). Staged result: 8 files changed, 771 insertions, 0 deletions (`docs/research/paper-section8-noisy-draft-506.md`, `docs/research/paper-section8-noisy-part2-506.md`, `docs/research/paper-section8-noisy-part3-506.md`, `paper/sections/08-algorithmic-complexity.tex`, `paper/sections/b-epistemic-ledger.tex`, `scripts/verify_506_paper_section8.py`, `scripts/verify_506_paper_section8_part2.py`, `scripts/verify_506_paper_section8_part3.py`).
   - `git merge-tree` for the audit branch likewise produced no conflict markers; audit branch adds only `docs/research/paper-section8-noisy-part3-506-repair-audit.md`.

3. **Repair content / audit PASS confirmation.**
   - Repair commit diff (only 5 files): removes stray `EOF`/`echo done` artifact from `docs/research/paper-section8-noisy-draft-506.md`; adds `Inputs note` in `docs/research/paper-section8-noisy-part3-506.md` recording missing `HANDOVER.md` / `docs/research/proofhygiene3-506.md` as not provided (no invented content); no math/scope wording change to the B=L-only/no-completion/no-general-lower-bound claims in the paper/ledger.
   - Audit note (`715762fb:docs/research/paper-section8-noisy-part3-506-repair-audit.md`) verdict is PASS with itemized evidence; it also notes the repair branch is behind optimal-noisy (stale base) but reports no conflict analysis.
   - `HANDOVER.md` and `docs/research/proofhygiene3-506.md` are absent on current `origin/optimal-noisy` (confirmed by `ls`/`git ls-tree`), so the repair's "not provided" input note remains accurate.

4. **Verifiers / scripts cited by audit (run on repair content).** Executed in a detached temp worktree of `f6efeff2` (`/tmp/opencode/repair-target`, removed after run):
   - `python3 scripts/verify_506_paper_section8.py` -> `paper Section 8 noisy draft verification: OK` (exit 0)
   - `python3 scripts/verify_506_paper_section8_part2.py` -> `paper Section 8 part 2 noisy Lean endpoint index verification: OK` (exit 0)
   - `python3 scripts/verify_506_paper_section8_part3.py` -> `paper Section 8 part 3 noisy formal guard verification: OK` (exit 0)
   - `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0)
   - Original audit verifier extracted from `fefed8ae:scripts/verify_506_paper_section8_part3_audit.py`:
     - `python3 /tmp/opencode/verify_506_paper_section8_part3_audit.py --target .` -> `NOTE: draft note stray EOF/echo done lines not present (repaired or different)` / `paper Section 8 part 3 audit verification: OK` (exit 0)
     - `python3 /tmp/opencode/verify_506_paper_section8_part3_audit.py --target . --mutate` -> expected-fail `FAIL (expected)` (exit 0)

## Stale-file / conflict notes

- **Stale base, no text conflict:** repair is based on `54d3c4b5` (merge-base with optimal-noisy `1fe7df28`), audit on `472819d8`; both are behind `96b0e97d` but merge cleanly. No file-content conflict detected.
- **Stacked content:** the repair branch carries the part1/part2 commits as ancestors (`7597d70c`, `54d3c4b5`) plus the part3 repair (`f6efeff2`); merging the repair branch into optimal-noisy brings the whole part1+part2+part3 paper-section-8 noisy draft stack (all 8 files are new/modifications not present on optimal-noisy). This is the intended content stack, but the integrator should merge the repair branch (not only the audit branch) to land the paper text/notes/scripts.
- **Audit note is separate:** the audit branch adds only the PASS audit record; it does not contain the repair content. Merging audit alone would not land the repair.
- **No HANDOVER/proofhygiene3 inputs on optimal-noisy:** absence matches the repair's recorded "not provided" note.
- **Not run:** paper build/LaTeX, Lean build (no Lean source changes in target; original audit recorded paper build success).

## Explicit merge instructions (if PASS)

Verdict is PASS. Suggested integration on `origin/optimal-noisy` (integrator worktree; do not merge on this packet branch):

1. `git fetch origin optimal-noisy research/506-s51-papersec8part3repair-20261226 research/506-s51-papersec8part3repairaudit-20261226`
2. `git checkout -B integrate-506-papersec8part3 origin/optimal-noisy`
3. `git merge --no-ff origin/research/506-s51-papersec8part3repair-20261226`  (lands part1+part2+part3 repair stack; expected clean merge per simulation)
4. Optionally also `git merge --no-ff origin/research/506-s51-papersec8part3repairaudit-20261226` to land the audit record on optimal-noisy history (also clean), or cherry-pick/carry the audit note as preferred by integration policy.
5. Re-run on the merged result: `python3 scripts/verify_506_paper_section8.py && python3 scripts/verify_506_paper_section8_part2.py && python3 scripts/verify_506_paper_section8_part3.py && python3 scripts/check-research-docs.py` (and the original audit verifier if desired).
6. Only after independent review/required checks: fast-forward/integrate into `main` per repo policy. Do not use GitHub web merge if it would create a noncompliant commit.

Risk note: integration should preserve the B=L-only/no-completion/no-general-lower-bound scope wording exactly; no other noise rates.

## Ledger

**Question.** Are repair `f6efeff2` (`origin/research/506-s51-papersec8part3repair-20261226`) and audit `715762fb` (`origin/research/506-s51-papersec8part3repairaudit-20261226`, PASS) merge-ready against current `origin/optimal-noisy` (`96b0e97d`)?

**Result.** PASS (merge-ready). Both branches merge cleanly into `96b0e97d` (merge simulation: no conflicts; repair merge stages 8 files, 771 insertions). The cited verifiers all pass on the repair content, and the original audit verifier passes including `--mutate` expected-fail.

**Epistemic class.** [evidence] for command outcomes (merge-tree/merge simulation, verifier runs, file/branch identity checks); [judgement] for merge-readiness/scope conformance summary.

**Assumptions.** Scope lock per `docs/research/joint-input-linear-goal-506.md` (exactly `epsilon = 1/20`, B=L guard only, no completion/lower-bound claims). No paper build or Lean build run. Merge-cleanliness assessed by git merge-tree + temp-worktree merge simulation against `96b0e97d`; no integration commit was created.

**Evidence.** Commands recorded above (identity, merge-base, merge-tree, temp merge simulation, four verifiers, extracted original audit verifier + mutate). Inspected repair diff and audit note; confirmed absent `HANDOVER.md`/`proofhygiene3-506.md` on optimal-noisy.

**Failed approaches.** None.

**Recommended next packet.** Integrate the repair branch (and optionally the audit-note branch) into `origin/optimal-noisy` per instructions above; re-run the four verifiers on the merged result; then continue M2 residual / B>L feasible sample-size work. Do not claim M2/M3/M4 completion.

**Branch and commit.** Audit/merge-readiness branch `research/506-s51-papersec8part3mergeaudit-20261226` (based on `origin/optimal-noisy` `96b0e97d`), commit recorded after verification.
