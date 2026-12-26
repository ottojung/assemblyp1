# Paper Section 8 noisy part 3 integration prep (#506, M4)

Status: integration-prep note; no math/scope change. Milestones 2, 3 and 4 of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) are not claimed
complete. Scope lock: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths, unknown
length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads
of length `L`, estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates; no general
lower bound.

## What was integrated

Clean integration branch based on current `origin/optimal-noisy`
(`96b0e97d881f066c099f10fbea7a85c7a92f295c`, 2026-12-26) containing the
repaired part-3 content:

- `f6efeff2` "Repair paper Section 8 noisy part 3 hygiene (audit #506)"
  (audit PASS: `715762fb79bf438eaa8ad57ee5c7b5e2b208629e`
  `research/506-s51-papersec8part3repairaudit-20261226`,
  `docs/research/paper-section8-noisy-part3-506-repair-audit.md`).

Because part 3 depends on the part 1/part 2 paper Section 8 noisy commits,
which were not yet on `origin/optimal-noisy`, the clean branch cherry-picked
the prerequisite chain in order before the repair:

1. `7597d70c` "research: draft paper Section 8 noisy subsection at epsilon=1/20 (#506 M4)"
2. `54d3c4b5` "research: add Lean endpoint index subsection to paper Section 8 (part 2) (#506 M4)"
3. `f6efeff2` "Repair paper Section 8 noisy part 3 hygiene (audit #506)"

All three cherry-picked cleanly onto `origin/optimal-noisy` (no content
conflicts; no math/scope changes).

## Commands and results

Run in worktree `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/papersec8part3integrate`
on branch `research/506-s51-papersec8part3integrate-20261226`:

- `git cherry-pick 7597d70c 54d3c4b5 f6efeff2` (with Otto Jung author/committer env and `-c commit.gpgsign=true`)
  - result: all three applied cleanly (new commits `631853c7`, `529a2de9`, `92be72c7`).
- `python3 scripts/verify_506_paper_section8.py`
  - result: `paper Section 8 noisy draft verification: OK` (exit 0).
- `python3 scripts/verify_506_paper_section8_part2.py`
  - result: `paper Section 8 part 2 noisy Lean endpoint index verification: OK` (exit 0).
- `python3 scripts/verify_506_paper_section8_part3.py`
  - result: `paper Section 8 part 3 noisy formal guard verification: OK` (exit 0).
- `python3 scripts/check-research-docs.py`
  - result: `research documentation integrity checks passed` (exit 0).

Not run: `paper/build.sh` (no LaTeX toolchain change needed for this integration prep; original part-3 audit recorded a successful build), no Lean build.

## Ledger

**Question.** Can the repaired paper Section 8 noisy part 3 content (`f6efeff2`,
audit PASS `715762fb`) be placed as a clean branch on current
`origin/optimal-noisy` for merge-readiness?

**Result.** Yes. The part 1/2/3 repair chain cherry-picks cleanly onto
`origin/optimal-noisy` (`96b0e97d`). The cited Section 8 verifiers and
`check-research-docs.py` pass. No math/scope changes.

**Epistemic class.** [evidence] for cherry-pick cleanliness and verifier
command outcomes; [imported] for the part-3 repair audit PASS (`715762fb`) and
the original mathematical claims cited by the integrated notes/subsections.
No new mathematical claim.

**Assumptions.** Scope lock per
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20`, `B = L` guard only, no completion/lower-bound claims).
Integration includes prerequisite part 1/2 commits because they are required
for part 3 coherence and were absent from `origin/optimal-noisy`.

**Evidence.** Branch `research/506-s51-papersec8part3integrate-20261226` based
on `origin/optimal-noisy` `96b0e97d`; cherry-picked commits `7597d70c`,
`54d3c4b5`, `f6efeff2`; verifiers
`scripts/verify_506_paper_section8.py`,
`scripts/verify_506_paper_section8_part2.py`,
`scripts/verify_506_paper_section8_part3.py`; `scripts/check-research-docs.py`.

**Failed approaches.** Cherry-picking only `f6efeff2` onto `origin/optimal-noisy`
conflicted because part 1/2 prerequisites (draft note, conditional theorem,
endpoint-index subsection/ledger rows) are not on optimal-noisy; resolved by
cherry-picking the prerequisite chain in order (no content edits).

**Recommended next packet.** Review/merge the clean integration branch into
`optimal-noisy` through the normal reviewed integration route (do not use a
GitHub web merge that breaks Otto-signed attribution policy); then continue M2
residual / `B > L` feasible sample-size work. Do not claim M2/M3/M4 completion.

**Branch and commit.** Branch `research/506-s51-papersec8part3integrate-20261226`
based on `origin/optimal-noisy` `96b0e97d`; note commit recorded on this branch.
