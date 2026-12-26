# Paper Section 8 noisy draft part 3 (506) — repair audit

**Date:** 2026-12-26
**Reviewer packet:** `research/506-s51-papersec8part3repairaudit-20261226` (own worktree `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/papersec8part3repairaudit`, based on `origin/optimal-noisy` = `472819d824b443a33eefdb89850d4309bb72e60c`).
**Target under audit (read-only):** `origin/research/506-s51-papersec8part3repair-20261226` at commit `f6efeff2ca947971076fdaa961ea46f8d91d1ad6` ("Repair paper Section 8 noisy part 3 hygiene (audit #506)").
**Original audit:** `docs/research/paper-section8-noisy-part3-506-review.md` at `fefed8ae01c2dcdf511d1cf200fca7a75a8c48a4` (verdict: PASS with repairs).
**Scope lock (audited, not relaxed):** exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths, unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of length `L`, estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates; no general lower bound; no unproved milestone completion.

## Verdict

**PASS**. The two hygiene repairs requested by the original audit are applied; no mathematical/scope overclaim was introduced; B=L-only/no-completion/no-general-lower-bound wording remains intact.

## Itemized findings

1. **Stray EOF/echo-done removed (OK, repaired).** At base `54d3c4b5` (`docs/research/paper-section8-noisy-draft-506.md`) the draft note ended with stray heredoc artifact lines `EOF` and `echo done`. At `f6efeff2` those lines are absent; the file ends at the intended `Branch and commit` sentence. Confirmed by direct inspection and by the original audit verifier NOTE (`draft note stray EOF/echo done lines not present (repaired or different)`).
2. **Missing-input note handled as stated (OK, repaired).** The original audit requested that missing `HANDOVER.md` / `docs/research/proofhygiene3-506.md` inputs be added or explicitly recorded as not provided, with no invented content. `docs/research/paper-section8-noisy-part3-506.md` now contains an `Inputs note` stating both were named as packet inputs but were not present in the worktree/target context and no content was invented (recorded as not provided). This satisfies the "record not provided" option; no content was invented.
3. **No math/scope overclaim introduced (OK).** The part-3 subsection/theorem/ledger remain B=L-only and explicitly non-completing: "progress report on milestone~3, not its completion, and it does not remove the conditional status of Theorem~\ref{thm:noisy-linear-optimal-conditional}"; "The capstone still requires $B=L$: for $B>L$ the existence of a feasible sample size remains the open milestone-2 upper bound"; "do not claim that milestone~3 is complete... or any general lower bound". The ledger row is marked `kernel` and states B=L only / does not cover B>L / does not close milestones 2--4 / introduces no general lower bound. No other noise rate is claimed. `U_a/U_b` nonemptiness and M2 conditional status remain stated.
4. **Lean link / traceability spot-check (OK).** The five B=L Lean endpoints cited in the section and ledger row (`Noisy5BLGuardCapstone.e43_guardSampleSize_general`, `Noisy5BLGuardSampleSize.sampleSize_le_const_mul_Nstar5`, `Noisy5BLGuardSampleSize.guardSample_le_const_mul_Nstar5`, `Noisy5BLGuardSampleSize.exists_feasible5`, `Noisy5BLGuardSampleSize.feasible5_sampleSize`) are present and were accepted by the original audit's mechanical source-name/link check; the original audit verifier's structural check passes against `f6efeff2`.
5. **No new issues found.** No repair-induced regression or scope drift observed in the inspected target files.

## Merge-cleanliness

`f6efeff2` is a single commit on top of `54d3c4b5` (`research: add Lean endpoint index subsection to paper Section 8 (part 2) (#506 M4)`), as stated in its message. `git merge-base f6efeff2 origin/optimal-noisy` is `1fe7df289af01c2c2b0d46d46eebb945dc9a5028`, i.e. the repair branch is **behind current `origin/optimal-noisy`** (`472819d8...`, which has advanced by many merge commits beyond `1fe7df28`). The branch is not rebased onto current optimal-noisy; merging/rebasing will require integration against the newer optimal-noisy tip (no conflict analysis performed here, read-only audit). This is reported, not fixed.

## Command evidence

Run against a detached temp worktree of `f6efeff2` (`.tmp-target`, removed after audit; commands executed in that worktree):

- `python3 scripts/verify_506_paper_section8.py` -> `paper Section 8 noisy draft verification: OK` (exit 0)
- `python3 scripts/verify_506_paper_section8_part2.py` -> `paper Section 8 part 2 noisy Lean endpoint index verification: OK` (exit 0)
- `python3 scripts/verify_506_paper_section8_part3.py` -> `paper Section 8 part 3 noisy formal guard verification: OK` (exit 0)
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0)

Original audit verifier (extracted from `fefed8ae:scripts/verify_506_paper_section8_part3_audit.py`, run against `.tmp-target`):
- `python3 /tmp/opencode/verify_506_paper_section8_part3_audit.py --target .tmp-target` -> `NOTE: draft note stray EOF/echo done lines not present (repaired or different)` / `paper Section 8 part 3 audit verification: OK` (exit 0)
- `python3 /tmp/opencode/verify_506_paper_section8_part3_audit.py --target .tmp-target --mutate` -> `NOTE: ...` / `verify_506_paper_section8_part3_audit.py --mutate: FAIL (expected)` (exit 0)

Not run: `paper/build.sh` / full paper build (not required; original audit recorded a successful build). No Lean build run (no Lean source changes in target).

## Ledger

**Question.** Did `f6efeff2` (repair of paper Section 8 noisy part 3, #506 M4) apply the original audit's hygiene repairs without introducing math/scope overclaim, and is the branch merge-clean relative to optimal-noisy?

**Result.** PASS. Both requested hygiene repairs are present (stray `EOF`/`echo done` removed from `docs/research/paper-section8-noisy-draft-506.md`; missing `HANDOVER.md`/`docs/research/proofhygiene3-506.md` inputs recorded as not provided in `docs/research/paper-section8-noisy-part3-506.md`). B=L-only/no-completion/no-general-lower-bound wording remains intact; no other noise rate or M2/M3 completion claim introduced.

**Epistemic class.** [judgement] for scope/wording conformance; [evidence] for verifier/inspection command outcomes; [imported] for the original audit's mechanical Lean-link resolution claim (rechecked structurally by the original audit verifier, not by a fresh Lean build).

**Assumptions.** Scope lock per `docs/research/joint-input-linear-goal-506.md` (exactly `epsilon = 1/20`, B=L guard only, no completion/lower-bound claims). Audit is read-only against target commit content; no paper build or Lean build was run.

**Evidence.** Target commit `f6efeff2` inspected (`git show`/temp worktree); base `54d3c4b5` compared for stray lines; verifiers `verify_506_paper_section8.py`, `verify_506_paper_section8_part2.py`, `verify_506_paper_section8_part3.py`, `check-research-docs.py` all passed on `f6efeff2`; original audit verifier from `fefed8ae` passed (including `--mutate` expected-fail).

**Failed approaches.** None needed; no repairs required beyond confirming the applied fixes.

**Recommended next packet.** Integrate/rebase the repaired part-3 branch onto current `origin/optimal-noisy` (resolve any conflicts) under the same scope lock; then continue M2 residual / B>L feasible sample-size work. Do not claim M2/M3/M4 completion.

**Branch and commit.** Audit branch `research/506-s51-papersec8part3repairaudit-20261226` (based on `origin/optimal-noisy` `472819d8`), commit recorded after verification.
