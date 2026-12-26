# Paper Section 8 noisy part 3 integration prep (506) — independent audit

**Date:** 2026-12-26
**Reviewer packet:** `research/506-s51-papersec8part3integrateaudit-20261226` (own worktree `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/papersec8part3integrateaudit`, based on `origin/optimal-noisy` = `96b0e97d881f066c099f10fbea7a85c7a92f295c`).
**Target (read-only):** `origin/research/506-s51-papersec8part3integrate-20261226` at commit `890e69765ececbf64d0cf6322099eafd9b42d89e` ("research: add part 3 Section 8 noisy integration prep note (#506 M4)").
**Original repair:** `f6efeff2ca947971076fdaa961ea46f8d91d1ad6` ("Repair paper Section 8 noisy part 3 hygiene (audit #506)").
**Prior audits read:** `715762fb79bf438eaa8ad57ee5c7b5e2b208629e` (`docs/research/paper-section8-noisy-part3-506-repair-audit.md`, PASS) and `d070beee2fbf51aa1230328d8b26004070d78ccb` (`docs/research/paper-section8-noisy-part3-506-merge-audit.md`, PASS/merge-ready).
**Scope lock (audited, not relaxed):** exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths, unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of length `L`, estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates; no general lower bound; no unproved milestone completion.

## Verdict

**PASS** (no repairs needed). The integration-prep branch content matches the repaired part-3 chain (`f6efeff2`) on the relevant files; the part-3 scope/wording guardrails remain intact (`B=L` only, no completion, no general lower bound, `epsilon=1/20` only); cited verifiers and `check-research-docs.py` pass on the target content; the branch is merge-clean against `origin/optimal-noisy` (`96b0e97d`). No merge performed.

## Checks performed

1. **Target identity / base.**
   - `git log --oneline -1 origin/research/506-s51-papersec8part3integrate-20261226` -> `890e6976 research: add part 3 Section 8 noisy integration prep note (#506 M4)`.
   - `git merge-base 890e6976 origin/optimal-noisy` -> `96b0e97d881f066c099f10fbea7a85c7a92f295c` (target is directly based on current `origin/optimal-noisy` tip).

2. **Content matches repaired part 3 (no math/scope drift).**
   - `git diff --name-only f6efeff2..890e6976 -- docs/research/paper-section8-noisy-draft-506.md docs/research/paper-section8-noisy-part3-506.md paper/sections/08-algorithmic-complexity.tex paper/sections/b-epistemic-ledger.tex scripts/verify_506_paper_section8_part3.py docs/research/paper-section8-noisy-part2-506.md scripts/verify_506_paper_section8.py scripts/verify_506_paper_section8_part2.py` produced no output: the repaired part-1/2/3 files are identical to `f6efeff2` content on the target.
   - `git diff --name-only 96b0e97d..890e6976` lists exactly the expected 9 files: part-1/2/3 notes, integrate note, the two paper section files, and the three verifiers. The only addition over the repaired chain is `docs/research/paper-section8-noisy-part3-506-integrate.md`.
   - Manual inspection of target `paper/sections/08-algorithmic-complexity.tex` confirms the formal-guard subsection is labeled `subsec:noisy-formal-guard` / `thm:noisy-formal-guard`, states `epsilon = 1/20`, `B=L` only, "progress report on milestone~3, not its completion", "does not remove the conditional status of Theorem~\ref{thm:noisy-linear-optimal-conditional}", "requires $B=L$: for $B>L$ the existence of a feasible sample size remains the open milestone-2 upper bound", and "do not claim that milestone~3 is complete, that the noisy constant matches or improves on the clean one, or any general lower bound."
   - Manual inspection of target `paper/sections/b-epistemic-ledger.tex` confirms row `thm-noisy-formal-guard` is `kernel` and states "Does not cover $B>L$, does not close milestones 2--4, and introduces no general lower bound." Conditional theorem row remains `conditional` and "Does not close milestones 2--4."
   - Manual inspection of target `docs/research/paper-section8-noisy-part3-506.md` confirms explicit non-claims (M2 not closed, M3 not complete, no general lower bound, no constant improvement, no promotion of finite computations) and the `Inputs note` recording missing `HANDOVER.md` / `docs/research/proofhygiene3-506.md` as not provided (no invented content).
   - `docs/research/paper-section8-noisy-draft-506.md` has no stray `EOF` / `echo done` lines (confirmed by tail/Python check).

3. **Merge-cleanliness vs `origin/optimal-noisy` (`96b0e97d+`).**
   - Merge base is `96b0e97d` (current optimal-noisy tip at audit time), so the target is a direct descendant stack on top of optimal-noisy.
   - `git merge-tree $(git merge-base origin/optimal-noisy 890e6976) origin/optimal-noisy 890e6976` produced no `<<<<<<<` / `=======` / `>>>>>>>` conflict markers (exit 0). No merge performed.

4. **Verifiers (run on target content).** Executed in a detached temp worktree of `890e6976` (`/tmp/opencode/target-890e6976`, removed after run):
   - `python3 scripts/verify_506_paper_section8.py` -> `paper Section 8 noisy draft verification: OK` (exit 0)
   - `python3 scripts/verify_506_paper_section8_part2.py` -> `paper Section 8 part 2 noisy Lean endpoint index verification: OK` (exit 0)
   - `python3 scripts/verify_506_paper_section8_part3.py` -> `paper Section 8 part 3 noisy formal guard verification: OK` (exit 0)
   - `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0)

## Scope/claim check summary

- `epsilon = 1/20` only: PASS (no other noise rate introduced/claimed).
- `B=L` only for the formal guard / no `B>L` closure: PASS.
- No milestone 2/3/4 completion claim: PASS (explicit non-completion/progress-report wording present).
- No general lower bound: PASS.
- No math/scope drift from repaired part 3 (`f6efeff2`): PASS (part-3-relevant files identical).

## Inputs note

`HANDOVER.md` was named as a packet input but is not present in this worktree, on the target branch, or on `origin/optimal-noisy`; this is consistent with the repaired part-3 note's recorded "not provided" input note. No content was invented.

## Ledger

**Question.** Is `origin/research/506-s51-papersec8part3integrate-20261226` at `890e6976` an audit-clean, merge-clean integration-prep branch for the repaired paper Section 8 noisy part 3 (#506 M4) on current `origin/optimal-noisy`?

**Result.** PASS. The target carries the repaired part-1/2/3 chain plus one integrate note on top of `origin/optimal-noisy` `96b0e97d`; repaired part-3 content matches `f6efeff2`; B=L-only/no-completion/no-general-lower-bound/epsilon=1/20-only guardrails are intact; verifiers and research-doc checks pass; merge is clean (direct descendant, no merge-tree conflicts). No repairs needed.

**Epistemic class.** [evidence] for command outcomes (identity, diff/merge-base/merge-tree, verifier runs, file inspection); [judgement] for scope/wording conformance summary. No new mathematical claim.

**Assumptions.** Scope lock per `docs/research/joint-input-linear-goal-506.md` (exactly `epsilon = 1/20`, `B=L` guard only, no completion/lower-bound claims). Audit is read-only; no paper build and no Lean build were run. Merge-cleanliness assessed by merge-base/merge-tree against `96b0e97d`.

**Evidence.** Target commit `890e6976`; repair `f6efeff2`; prior audits `715762fb` and `d070beee`; `git diff` showing part-3-relevant files identical to repair; `git merge-base` = `96b0e97d`; merge-tree no-conflict; verifiers `verify_506_paper_section8.py`, `verify_506_paper_section8_part2.py`, `verify_506_paper_section8_part3.py`, `check-research-docs.py` all exit 0 on target worktree.

**Failed approaches.** None. No repairs required.

**Recommended next packet.** Integrate the target branch into `optimal-noisy` through the normal reviewed, Otto-signed integration route (not GitHub web merge if it would create a noncompliant commit); re-run the four verifiers on the merged result. Then continue M2 residual / `B > L` feasible sample-size work. Do not claim M2/M3/M4 completion.

**Branch and commit.** Audit branch `research/506-s51-papersec8part3integrateaudit-20261226` (based on `origin/optimal-noisy` `96b0e97d`), commit recorded after verification.
